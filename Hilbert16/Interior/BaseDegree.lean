module

public import Hilbert16.Interior.BaseField

@[expose] public section

/-! # Specializing and differentiating annihilating polynomials -/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base

variable {α X : Type} (F : Setting α X)

abbrev K := rational F
abbrev into := algebraMap (K F) (FieldAt F)
abbrev point (x : X) := Pi.evalRingHom (fun _ : X => ℂ) x

instance : CharZero (FieldAt F) where
  cast_injective := by
    intro a b h
    rw [← map_natCast (germ F) a,← map_natCast (germ F) b,germ_eq] at h
    obtain ⟨x,h⟩ := h.exists
    exact Nat.cast_injective (R := ℂ) h

variable {m : ℕ}
open Scalar

def pack (a : X → Coeff m) : Polynomial (X → ℂ) :=
  ∑ i, Polynomial.C (fun x => a x i) * Polynomial.X^i.val

theorem pack_point (a : X → Coeff m) (x : X) :
    (pack a).map (point x) = algebraic (a x) := by
  simp [pack,algebraic,Polynomial.map_sum,point]

theorem compatible {q : Polynomial (K F)} {p : Polynomial (X → ℂ)}
    (hp : p.map (germ F) = q.map (into F)) (z : X → ℂ) :
    Polynomial.aeval (germ F z) q = 0 ↔ ∀ᶠ x in F.filter, (p.map (point x)).eval (z x) = 0 := by
  have ht (x : X) : (p.map (point x)).eval (z x) = p.eval z x := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (point x) z
  simp only [ht]
  rw [Polynomial.aeval_def,← Polynomial.eval_map,← hp,Polynomial.eval_map,
    Polynomial.eval₂_at_apply,← map_zero (germ F),germ_eq]
  rfl

structure Reading (q : Polynomial (K F)) (a : X → Coeff m) : Prop where
  coeff : ∀ i, germ F (fun x => a x i) = into F (q.coeff i.val)
  full : (pack a).map (germ F) = q.map (into F)

theorem reading (q : Polynomial (K F)) (h : q.natDegree ≤ m) : ∃ a : X → Coeff m, Reading F q a := by
  choose u hu using fun i : Fin (m+1) => germ_onto F (into F (q.coeff i.val))
  let a : X → Coeff m := fun x i => u i x
  refine ⟨a,hu,?_⟩
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range]
  simp [pack,a,Polynomial.map_sum,hu]

variable {F} {q : Polynomial (K F)} {a : X → Coeff m}

theorem Reading.nonzero (h : Reading F q a) (hq : q ≠ 0) (hd : q.natDegree ≤ m) :
    ∀ᶠ x in F.filter, a x ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  let i : Fin (m+1) := ⟨q.natDegree,Nat.lt_succ_of_le hd⟩
  have h₀ : germ F (fun x => a x i) = 0 := (germ_eq F).mpr (he.mono fun _ h => congrFun h i)
  rw [h.coeff] at h₀
  have hz := (map_eq_zero (into F)).mp h₀
  exact hq (Polynomial.leadingCoeff_eq_zero.mp hz)

theorem Reading.root (h : Reading F q a) {z : X → ℂ} (hz : Polynomial.aeval (germ F z) q = 0) :
    ∀ᶠ x in F.filter, poly (a x) (z x) = 0 := by
  simpa only [pack_point,algebraic_eval] using (compatible F h.full z).mp hz

theorem derivative_nonzero (hq : q ≠ 0) {z : FieldAt F} (hz : Polynomial.aeval z q = 0) :
    q.derivative ≠ 0 := by
  intro he
  have h := Polynomial.eq_C_of_derivative_eq_zero he
  rw [h,Polynomial.aeval_C] at hz
  have h₀ := (map_eq_zero (into F)).mp hz
  exact hq (h.trans (by simp [h₀]))

theorem Reading.center (h : Reading F q a) (hd : q.natDegree ≤ m)
    (hq : q.derivative ≠ 0) {c : X → ℂ} (hc : ∀ᶠ x in F.filter, c x ∈ centers (a x)) :
    germ F c = 0 ∨ Algebraic (K F) (m-1) (germ F c) := by
  simp only [centers,Finset.mem_insert,Multiset.mem_toFinset] at hc
  rcases Ultrafilter.eventually_or.mp hc with h₀|hc
  · exact Or.inl ((germ_eq F).mpr h₀)
  refine Or.inr ⟨_,hq,(Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd _),?_⟩
  have hh : (pack a).derivative.map (germ F) = q.derivative.map (into F) := by
    rw [← Polynomial.derivative_map,← Polynomial.derivative_map,h.full]
  refine (compatible F hh c).mpr ?_
  filter_upwards [hc] with x hx
  rw [← Polynomial.derivative_map,pack_point]
  exact Polynomial.isRoot_of_mem_roots hx

theorem Reading.shift (h : Reading F q a) (c : X → ℂ) (i : Fin (m+1)) :
    germ F (fun x => Scalar.shift (a x) (c x) i) ∈ IntermediateField.adjoin (K F) {germ F c} := by
  let M := IntermediateField.adjoin (K F) {germ F c}
  have he : (fun x => Scalar.shift (a x) (c x) i) =
      ∑ j : Fin (m+1), (fun x => a x j)*(j.val.choose i.val:(X → ℂ))*c^(j.val-i.val) := by
    ext x
    simp [Scalar.shift,Finset.sum_apply]
  rw [he,map_sum]
  refine M.sum_mem fun j _ => ?_
  rw [map_mul,map_mul,map_natCast,map_pow,h.coeff]
  exact M.mul_mem (M.mul_mem (M.algebraMap_mem _) (M.natCast_mem _))
    (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) (j.val-i.val))

end Hilbert16.Interior.Base
