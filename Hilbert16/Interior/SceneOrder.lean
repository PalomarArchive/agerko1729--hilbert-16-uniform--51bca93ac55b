module

public import Hilbert16.Interior.SceneShift

@[expose] public section

/-! # Multiplicity of the limiting state and depressed data -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar

variable {α : Type} {U : Generic α} {m : ℕ}

structure Order (a : Coeff m) (i : Fin (m+1)) : Prop where
  lower : ∀ j, j < i → a j = 0
  active : a i ≠ 0

theorem exists_order {a : Coeff m} (ha : a ≠ 0) : ∃ i, Order a i := by
  classical
  let s := Finset.univ.filter fun i => a i ≠ 0
  have hm (j) : j ∈ s ↔ a j ≠ 0 := by simp [s]
  have hn : s.Nonempty := by
    by_contra! h
    exact ha (funext fun i => not_not.mp ((hm i).not.mp (by simp [h])))
  let i := s.min' hn
  exact ⟨i,fun j h => by by_contra! he; exact h.not_ge (s.min'_le _ ((hm j).mpr he)),
    (hm i).mp (s.min'_mem hn)⟩

theorem order_derivative {n : Coeff m} {y : ℂ} (j : Fin m) (hj : 0 < j.val)
    (h : Order (shift n y) j.succ) : poly n y = 0 ∧ deriv (poly n) y = 0 := by
  let i : Fin m := ⟨0,by omega⟩
  have h₀ := h.lower 0 (show 0 < j.succ by simp)
  have h₁ := h.lower i.succ (show i.succ < j.succ by exact Nat.succ_lt_succ hj)
  have hd := (shift_rate n i y).deriv
  rw [h₁,mul_zero,show i.castSucc = 0 from rfl] at hd
  simp only [shift_zero] at h₀ hd
  exact ⟨h₀,hd⟩

theorem continuous_shift (m : ℕ) : Continuous (fun w : Coeff m × ℂ => shift w.1 w.2) := by
  unfold shift
  fun_prop

theorem shift_limit {a : Line α → Coeff m} {b : Coeff m} {c : RealAt α} {y : ℝ}
    (h : Tendsto a U.line (𝓝 b)) (hc : Tendsto c U.line (𝓝 y)) :
    Tendsto (fun z => shift (a z) (c z)) U.line (𝓝 (shift b y)) := by
  have hv := ((continuous_shift m).tendsto (b,(y:ℂ))).comp
    (h.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp hc))
  simpa only [Function.comp_def] using hv

theorem poly_limit {a : Line α → Coeff m} {b : Coeff m} {c : RealAt α} {y : ℝ}
    (h : Tendsto a U.line (𝓝 b)) (hc : Tendsto c U.line (𝓝 y)) :
    Tendsto (fun z => poly (a z) (c z)) U.line (𝓝 (poly b y)) := by
  simpa only [shift_zero] using tendsto_pi_nhds.mp (shift_limit h hc) 0

namespace Field
variable {A : Field U m} (N : Node A) {j : Fin m} {c : RealAt α}

structure Depressed (A : Field U m) (j : Fin m) where
  n : Coeff m
  d : Coeff m
  order : Order n j.succ
  denominator : d 0 = 1
  num_limit : Tendsto A.num U.line (𝓝 n)
  den_limit : Tendsto A.den U.line (𝓝 d)
  state_limit : Tendsto A.state.sample U.filter (𝓝 0)
  exact_at : ∀ᶠ z in U.base, A.num z 0 = 0 ∧ A.den z 0 = 1 ∧ A.num z j.castSucc = 0

theorem Node.depress (hj : 0 < j.val) (ho : Order (shift N.n N.y) j.succ) :
    ∃ (c : RealAt α) (hc : RealExpr U c),
      (∀ᶠ z in U.base, A.head c z ≠ 0) ∧ Nonempty (Depressed (A.centered hc) j) := by
  obtain ⟨h₀,h₁⟩ := order_derivative j hj ho
  obtain ⟨c,hc,ht,he⟩ := candidate A.hn A.hd (A.real.mono fun _ h => h.2) N.num_limit N.den_limit h₀ h₁
    N.regular j (ho.lower _ (by simp)) ho.active
  change RealExpr U c at hc
  let b := poly N.d N.y
  have hb : b ≠ 0 := N.regular
  let s := shift N.n N.y
  let d := shift N.d N.y
  have hA := poly_limit N.num_limit ht
  have hB := poly_limit N.den_limit ht
  have hC := shift_limit N.num_limit ht
  have hD := shift_limit N.den_limit ht
  have hn : ∀ᶠ z in U.base, A.head c z ≠ 0 :=
    (Expr.eval A.hd hc.expr).control.lift_ne (hB.eventually_ne hb)
  refine ⟨c,hc,hn,⟨⟨b⁻¹ • s,b⁻¹ • d,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · exact ⟨fun i hi => mul_eq_zero_of_right _ (ho.lower _ hi),mul_ne_zero (inv_ne_zero hb) ho.active⟩
  · change b⁻¹ * shift N.d N.y 0 = 1
    rw [shift_zero]
    exact inv_mul_cancel₀ hb
  · have h := ((hB.pow 2).inv₀ (pow_ne_zero _ hb)).smul ((hB.smul hC).sub (hA.smul hD))
    have he : (b^2)⁻¹ • (b • s-poly N.n N.y • d) = b⁻¹ • s := by
      rw [h₀,zero_smul,sub_zero,smul_smul,show (b^2)⁻¹*b = b⁻¹ by field_simp]
    rw [← he]
    exact h
  · exact (hB.inv₀ hb).smul hD
  · have ht' : Tendsto (c ∘ project) U.filter (𝓝 N.y) := ht
    have h := N.state_limit.sub ht'
    rw [sub_self] at h
    refine h.congr' (.of_forall fun z => ?_)
    simp only [centered,Coordinate.sample,Function.comp_apply]
    rw [Coordinate.transform_val,div_one]
  filter_upwards [hn,he] with z hn he
  simp only [centered,shiftNum,shiftDen,Pi.smul_apply,smul_eq_mul,cap_zero,mul_zero,shift_zero,he,true_and,and_true]
  exact inv_mul_cancel₀ hn

end Field
end Hilbert16.Interior.Scene
