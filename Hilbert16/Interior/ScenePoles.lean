module

public import Hilbert16.Interior.SceneResolve

@[expose] public section

/-! # A real moving center separating every pole from the physical state -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar

variable {α : Type} {U : Generic α} {m : ℕ}

def Apart (a : Coeff m) (t : ℝ) := ∀ w : ℂ, poly a w = 0 → |t| ≤ ‖(t:ℂ)-w‖

theorem near_pole (a : Coeff m) (ha : a ≠ 0) (y : ℝ) :
    ∃ c : ℂ, (c = 0 ∨ poly a c = 0) ∧ Apart (shift a c.re) (y-c.re) := by
  obtain ⟨b,k,hk⟩ := Poles.factorization ha
  obtain ⟨r,h₁,h₂⟩ := Poles.nearest k b y
  let c := r.pole.elim 0 b
  have he : c.re = r.center b := by unfold c Poles.Ray.center; cases r.pole <;> simp
  refine ⟨c,?_,?_⟩
  · unfold c
    cases r.pole with
    | none => exact .inl rfl
    | some i =>
      rcases lt_or_ge i k with h|h
      · exact .inr (hk.root h)
      exact .inl (hk.pad i h)
  intro w hw
  rw [poly_shift,hk.factor] at hw
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left hk.nonzero)
  have ht := h₂ i
  rw [r.distance,h₁,← he,← sub_eq_zero.mp hi] at ht
  rw [Complex.ofReal_sub,sub_sub]
  exact ht

theorem pole_center {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
    (hn : ∀ᶠ z in U.line, a z ≠ 0) (y : Point α → ℝ) :
    ∃ c : RealAt α, RealExpr U c ∧
      ∀ᶠ x in U.filter, Apart (shift (a (project x)) (c (project x))) (y x-c (project x)) := by
  classical
  let z := fun x => if h : a (project x) ≠ 0 then (near_pole _ h (y x)).choose else 0
  have he : ∀ᶠ x in U.filter, (z x = 0 ∨ poly (a (project x)) (z x) = 0) ∧
      Apart (shift (a (project x)) (z x).re) (y x-(z x).re) := by
    filter_upwards [show ∀ᶠ x in U.filter, a (project x) ≠ 0 from hn] with x h
    simp only [z,dite_eq_left h]
    exact (near_pole _ h (y x)).choose_spec
  by_cases hh : ∀ᶠ x in U.filter, z x = 0
  · refine ⟨_,RealExpr.const U 0,?_⟩
    filter_upwards [he,hh] with x h h₀
    simpa only [h₀,Complex.zero_re] using h.2
  have hr := (he.and (Ultrafilter.eventually_not.mpr hh)).mono fun _ h => h.1.1.resolve_left h.2
  obtain ⟨f,hf,_,hg⟩ := Expr.select_root ha hn hr
  refine ⟨fun x => (f x).re,hf.real,?_⟩
  filter_upwards [he,hg] with x h h'
  simpa only [h'] using h.2

namespace Apart
variable {a : Coeff m} {t : ℝ}

theorem rescale (h : Apart a t) {s : ℝ} (hs : s ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    Apart (u • dilate a s) (t/s) := by
  intro w hw
  rw [eval_smul,poly_dilate] at hw
  have he := h _ ((mul_eq_zero.mp hw).resolve_left hu)
  have eq : (↑(t/s):ℂ)-w = ((t:ℂ)-s*w)/s := by
    rw [Complex.ofReal_div]
    have := Complex.ofReal_ne_zero.mpr hs
    field_simp
  rw [eq,abs_div,norm_div,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right he (abs_nonneg _)

theorem bound (h : Apart a t) (ht : t ≠ 0) :
    ‖frameAt a t ((t:ℂ)/2)‖ ≤ 2^m * ‖poly a t‖ := by
  have ha : a ≠ 0 := by
    intro he
    have := h t (by simp [he,poly])
    simp [ht] at this
  obtain ⟨b,k,hk⟩ := Poles.factorization ha
  have hn := Complex.ofReal_ne_zero.mpr ht
  have hr : (t:ℂ)/2 ≠ 0 := div_ne_zero hn (by norm_num)
  have he : 2*‖(t:ℂ)/2‖ = |t| := by simp; ring
  obtain ⟨hv,hh⟩ := guard (c := (t:ℂ)) (Nat.le_of_lt_succ k.isLt) hk.nonzero hr hk.factor
    (fun i => he.le.trans (h _ (hk.root (show Poles.index k i < k from i.isLt))))
  have hu := hh.coefficients
  rw [denominatorAt,norm_smul,norm_inv,← div_eq_inv_mul,div_le_iff₀ (norm_pos_iff.mpr hv)] at hu
  exact hu

theorem regular {X : Type} {F : Ultrafilter X} {d : X → Coeff m} {s : X → ℝ}
    (h : ∀ᶠ x in F, Apart (d x) (s x)) (hd : Tendsto d F (𝓝 a)) (hs : Tendsto s F (𝓝 t))
    (ha : a ≠ 0) (ht : t ≠ 0) : poly a t ≠ 0 := by
  have hm : ∀ᶠ x in F, ‖frameAt (d x) (s x) ((s x:ℂ)/2)‖ ≤ 2^m * ‖poly (d x) (s x)‖ :=
    (h.and (hs.eventually_ne ht)).mono fun _ h => h.1.bound h.2
  have hf : Continuous (fun z : Coeff m × ℝ => ‖frameAt z.1 z.2 ((z.2:ℂ)/2)‖) := by
    unfold frameAt dilate shift; fun_prop
  have hg : Continuous (fun z : Coeff m × ℝ => 2^m * ‖poly z.1 z.2‖) := by unfold poly; fun_prop
  have hv := hd.prodMk_nhds hs
  have hh := le_of_tendsto_of_tendsto (hf.continuousAt.tendsto.comp hv) (hg.continuousAt.tendsto.comp hv) hm
  intro he
  rw [he,norm_zero,mul_zero,norm_le_zero_iff] at hh
  exact dilate_nonzero (shift_nonzero ha _) (div_ne_zero (Complex.ofReal_ne_zero.mpr ht) (by norm_num)) hh

end Apart
end Hilbert16.Interior.Scene

