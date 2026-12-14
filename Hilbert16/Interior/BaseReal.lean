module

public import Hilbert16.Interior.BaseClosure

@[expose] public section

/-! # Real parts, moduli and rational powers of algebraic data -/

noncomputable section
open Set Filter
open scoped ComplexConjugate
namespace Hilbert16.Interior.Base

variable {α X : Type} (F : Setting α X)

def conjugate : FieldAt F →+* FieldAt F where
  toFun := Filter.Germ.map (starRingEnd ℂ)
  map_one' := (germ_eq F).mpr (.of_forall fun _ => map_one (starRingEnd ℂ))
  map_zero' := (germ_eq F).mpr (.of_forall fun _ => map_zero (starRingEnd ℂ))
  map_mul' a b := Filter.Germ.inductionOn₂ a b fun _ _ =>
    (germ_eq F).mpr (.of_forall fun _ => map_mul (starRingEnd ℂ) _ _)
  map_add' a b := Filter.Germ.inductionOn₂ a b fun _ _ =>
    (germ_eq F).mpr (.of_forall fun _ => map_add (starRingEnd ℂ) _ _)

def bar : (α → ℂ) →+* (α → ℂ) :=
  RingHom.pi fun p => (starRingEnd ℂ).comp (Pi.evalRingHom (fun _ : α => ℂ) p)

theorem conjugate_lift (q : CoeffRing α) : conjugate F (lift F q) = lift F (q.map bar) := by
  apply (germ_eq F).mpr
  refine .of_forall fun x => ?_
  let h := Pi.evalRingHom (fun _ : α => ℂ) (F.parameter x)
  change conj (q.eval₂ h (F.variableAt x)) = (q.map bar).eval₂ h (F.variableAt x)
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map,Complex.conj_ofReal]
  rfl

theorem conjugate_rational {a : FieldAt F} (ha : a ∈ K F) : conjugate F a ∈ K F := by
  obtain ⟨p,q,_,rfl⟩ := ha
  rw [map_div₀,conjugate_lift,conjugate_lift]
  exact (K F).div_mem (lift_mem F _) (lift_mem F _)

variable {F} {u : X → ℂ}

theorem conjugate_mem (h : u ∈ ring F) : (fun x => conj (u x)) ∈ ring F := by
  let φ := ((conjugate F).comp (into F)).codRestrict (K F) (fun a => conjugate_rational F a.property)
  apply (integral_iff F _).mpr
  exact IsIntegral.map_of_comp_eq φ (conjugate F) rfl ((integral_iff F _).mp h)

theorem real_mem (h : u ∈ ring F) : (fun x => ((u x).re:ℂ)) ∈ ring F := by
  obtain h := div_mem ((ring F).add_mem h (conjugate_mem h)) (parameter_mem F (fun _ => 2))
  refine congr_mem h (.of_forall fun x => ?_)
  simp [Complex.add_conj]

theorem imaginary_mem (h : u ∈ ring F) : (fun x => ((u x).im:ℂ)) ∈ ring F := by
  obtain h := real_mem ((ring F).mul_mem h (parameter_mem F (fun _ => -Complex.I)))
  exact congr_mem h (.of_forall fun x => by simp [Complex.mul_re])

theorem modulus_mem (h : u ∈ ring F) : (fun x => (‖u x‖:ℂ)) ∈ ring F := by
  refine of_pow (n := 2) (by omega) (congr_mem ((ring F).mul_mem h (conjugate_mem h)) ?_)
  exact .of_forall fun _ => by simp [Complex.mul_conj,← Complex.sq_norm]

theorem intPower_mem (h : u ∈ ring F) (n : ℤ) : (fun x => u x^n) ∈ ring F := by
  cases n with
  | ofNat n => exact (ring F).pow_mem h n
  | negSucc n => exact inv_mem ((ring F).pow_mem h (n+1))

theorem absPower_mem (h : u ∈ ring F) (q : ℚ) : (fun x => power q (u x)) ∈ ring F := by
  refine of_pow q.den_pos (congr_mem (intPower_mem (modulus_mem h) q.num) (.of_forall fun x => ?_))
  have hn : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simp only [Pi.pow_apply,power,← Complex.ofReal_pow,← Complex.ofReal_zpow,
    ← Real.rpow_mul_natCast (norm_nonneg _),Rat.cast_def,div_mul_cancel₀ _ hn,Real.rpow_intCast]

end Hilbert16.Interior.Base

