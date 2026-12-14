module

public import Hilbert16.Interior.SceneBins

@[expose] public section

/-! # Passage from negligible lower terms to a single dominant power -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  (D : Coordinate U) (a : Line α → Coeff m) (i : Fin (m+1))

def Single := ∃ l : ℂ, l ≠ 0 ∧ ∀ k, Tendsto (fun x => terms D a x k/(D.sample x:ℂ)^i.val)
  U.filter (𝓝 (if k = i then l else 0))

variable {D a i}

theorem Single.dominant (hs : Single D a i) (ha : Expr U (fun z => a z i)) : Dominant D a i := by
  obtain ⟨l,hl,h⟩ := hs
  have hh := h i
  simp only [↓reduceIte] at hh
  have hn : ∀ᶠ x in U.filter, a (project x) i ≠ 0 := by
    filter_upwards [hh.eventually_ne hl] with x hx he
    simp [terms,dilate,he] at hx
  refine ⟨ha.control.lift_ne hn,fun k hk => ?_⟩
  have he := (h k).div hh hl
  simp only [ite_eq_right hk,zero_div] at he
  refine he.congr' ?_
  filter_upwards [D.nonzero] with x hn
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)) _ _

theorem Single.of_limits {n : Coeff m} (hi : n i ≠ 0) (ha : Tendsto a U.line (𝓝 n))
    (ht : Tendsto D.sample U.filter (𝓝 0))
    (hl : ∀ k, k < i → Tendsto (fun x => a (project x) k/(D.sample x:ℂ)^(i.val-k.val)) U.filter (𝓝 0)) :
    Single D a i := by
  have hf := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  refine ⟨_,hi,fun k => ?_⟩
  by_cases h : k < i
  · rw [ite_eq_right h.ne]
    refine (hl k h).congr' ?_
    filter_upwards [D.nonzero] with x hn
    have := Complex.ofReal_ne_zero.mpr hn
    rw [terms,dilate,pow_sub₀ _ this (show k.val ≤ i.val from h.le)]
    field_simp
  have hy : Tendsto (fun x => a (project x) k) U.filter (𝓝 (n k)) := tendsto_pi_nhds.mp ha k
  have he := hy.mul (hf.pow (k.val-i.val))
  have hh : n k * (↑(0:ℝ):ℂ)^(k.val-i.val) = if k = i then n i else 0 := by
    rcases eq_or_lt_of_le (le_of_not_gt h) with rfl|hh
    · simp
    simp [hh.ne',zero_pow (Nat.sub_ne_zero_of_lt hh)]
  rw [hh] at he
  refine he.congr' ?_
  filter_upwards [D.nonzero] with x hn
  simp only [Function.comp_apply,terms,dilate,pow_sub₀ _ (Complex.ofReal_ne_zero.mpr hn)
    (show i.val ≤ k.val from le_of_not_gt h)]
  ring

namespace Annular
variable (A : Annular U V)

def system : Field U A.m := { A.A with
  num := fun z => A.A.num z+A.b z • A.A.den z
  hn := fun i => (A.A.hn i).add (A.hb.mul (A.A.hd i))
  real := by
    filter_upwards [A.A.real,A.real] with z h hb
    exact ⟨h.1,fun i => by simp [hb,h.2.1 i,h.2.2 i],h.2.2⟩ }

theorem system_true : A.system.trueFor V := by
  refine A.motion.restrict (.of_forall fun z t ht => ⟨ht,?_⟩)
  change poly (A.A.den z) t ≠ 0 at ht
  simp only [system,Field.value,Field.withDrift,eval_smul,eval_add]
  field_simp
  ring

theorem denominator : Single A.A.state A.A.den 0 :=
  Single.of_limits (by simp [A.data.denominator]) A.data.den_limit A.data.state_limit (by simp)

theorem original : Single A.A.state A.A.num A.j.succ := by
  refine Single.of_limits A.data.order.active A.data.num_limit A.data.state_limit fun k hk => ?_
  by_cases h : k = 0
  · subst k
    have he : ∀ᶠ x in U.filter, A.A.num (project x) 0 = 0 :=
      (A.data.exact_at.filter_mono U.line_le).mono fun _ h => h.1
    exact tendsto_const_nhds.congr' (he.mono fun _ h => by simp [h])
  simpa only [Field.low,Field.gap,ite_eq_right h,Fin.val_succ] using A.small ⟨k,hk⟩

theorem numerator : Single A.A.state A.system.num A.j.succ := by
  obtain ⟨l,hl,h⟩ := A.original
  obtain ⟨d,_,hd⟩ := A.denominator
  have ht := A.small (Field.start A.j)
  simp only [Field.low,Field.start,↓reduceIte,Field.gap,Fin.val_zero,Nat.sub_zero] at ht
  refine ⟨l,hl,fun k => ?_⟩
  have he := (h k).add (ht.mul (hd k))
  simp only [zero_mul,add_zero,Fin.val_zero,pow_zero,div_one] at he
  refine he.congr' (.of_forall fun x => ?_)
  simp only [terms,dilate,system,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.val_succ]
  ring

def monomial : Monomial U V := ⟨A.m,A.system,A.system_true,A.j.succ,0,
  A.numerator.dominant (A.system.hn _),A.denominator.dominant (A.system.hd 0)⟩

end Annular
end Hilbert16.Interior.Scene

