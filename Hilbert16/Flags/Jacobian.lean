module

public import Hilbert16.Flags.FormalRoot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# The formal implicit equation with a regular Jacobian

The inverse Jacobian acts on the coefficient ring of the
following band. In particular, its entries can themselves be
arrays of lower depth.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R] [Fintype I] (S : Spectrum n)
variable (J : Matrix I I R) (B : I → List I → Series n R)

def mix (X : I → Series n R) (i : I) : Series n R :=
  ∑ j, Series.single 0 (J i j) * X j

theorem coeff_mix (X : I → Series n R) (i : I) (a : Exponent n) :
    (mix J X i).coeff a = J.mulVec (fun j => (X j).coeff a) i := by
  simp [mix,Series.coeff_sum,Series.coeff_single_mul,Matrix.mulVec,dotProduct]

theorem on_mix (X : I → Series n R) (hX : ∀ i, S.On (X i)) (i : I) :
    S.On (mix J X i) := by
  intro a ha
  by_contra hn
  have h (j) : (X j).coeff a = 0 := Classical.byContradiction fun he => hn (hX j he)
  apply ha
  simp [coeff_mix,Matrix.mulVec,dotProduct,h]

def premul (i : I) (w : List I) : Series n R := mix J (fun j => B j w) i

theorem premul_regular (h : S.Regular B) : S.Regular (premul J B) where
  supports i w := S.on_mix J _ (fun j => h.supports j w) i
  constant i := by simp [premul,coeff_mix,Matrix.mulVec,dotProduct,h.constant]
  linear i j := by simp [premul,coeff_mix,Matrix.mulVec,dotProduct,h.linear]

theorem term_premul (X : I → Series n R) (i : I) (w : List I) :
    term (premul J B i w) X w = mix J (fun j => term (B j w) X w) i := by
  simp only [term_eq,premul,mix,Finset.sum_mul,mul_assoc]

theorem evaluate_premul (X : I → Series n R) (i : I) :
    S.evaluate (premul J B i) X = mix J (fun j => S.evaluate (B j) X) i := by
  apply Series.ext
  intro a
  simp only [coeff_evaluate,term_premul,coeff_mix,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_comm

def Equation (X : I → Series n R) : Prop :=
  ∀ i, mix J X i + S.evaluate (B i) X = 0

variable [DecidableEq I]

theorem equation_iff (hJ : IsUnit J.det) (X : I → Series n R) :
    S.Equation J B X ↔ ∀ i, X i = S.evaluate (premul (-J⁻¹) B i) X := by
  let x (a : Exponent n) := fun i => (X i).coeff a
  let y (a : Exponent n) := fun i => (S.evaluate (B i) X).coeff a
  constructor
  · intro H i
    rw [S.evaluate_premul]
    apply Series.ext
    intro a
    rw [coeff_mix]
    have he : J.mulVec (x a) = -y a := by
      funext j
      have hh := congrArg (fun v : Series n R => v.coeff a) (H j)
      rw [Series.coeff_add,coeff_mix,Series.coeff_zero] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have ht : x a = (-J⁻¹).mulVec (y a) := by
      rw [Matrix.neg_mulVec,← Matrix.mulVec_neg,← he,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul J hJ,Matrix.one_mulVec]
    exact congrFun ht i
  · intro H i
    apply Series.ext
    intro a
    rw [Series.coeff_add,coeff_mix,Series.coeff_zero]
    have he : x a = (-J⁻¹).mulVec (y a) := by
      funext j
      exact (congrArg (fun v : Series n R => v.coeff a)
        ((H j).trans (S.evaluate_premul _ B X j))).trans (coeff_mix _ _ _ _)
    have ht : J.mulVec (x a) = -y a := by
      rw [he,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J hJ,Matrix.one_mulVec]
    exact add_eq_zero_iff_eq_neg.mpr (congrFun ht i)

def implicitRoot : I → Series n R := S.root (premul (-J⁻¹) B)

theorem implicitRoot_increment (i : I) : S.Increment (S.implicitRoot J B i) :=
  S.root_increment _ i

theorem implicitRoot_eq (hJ : IsUnit J.det) (h : S.Regular B) :
    S.Equation J B (S.implicitRoot J B) :=
  (S.equation_iff J B hJ _).mpr (S.root_eq _ (S.premul_regular _ B h))

theorem existsUnique_implicitRoot (hJ : IsUnit J.det) (h : S.Regular B) :
    ∃! X : I → Series n R, (∀ i, S.Increment (X i)) ∧ S.Equation J B X :=
  ⟨S.implicitRoot J B, ⟨S.implicitRoot_increment J B,S.implicitRoot_eq J B hJ h⟩,
    fun X hX => S.root_unique _ (S.premul_regular _ B h) X hX.1
      ((S.equation_iff J B hJ X).mp hX.2)⟩

theorem implicitRoot_recursion (h : S.Regular B) (i : I) (a : Exponent n) :
    (S.implicitRoot J B i).coeff a =
      (-J⁻¹).mulVec (fun j => ∑ w ∈ S.words I a,
        (term (B j w) (S.implicitRoot J B) w).coeff a) i := by
  have he := S.root_eq _ (S.premul_regular (-J⁻¹) B h) i
  rw [S.evaluate_premul] at he
  exact (congrArg (fun v : Series n R => v.coeff a) he).trans (coeff_mix _ _ _ _)

end Hilbert16.Flags.Spectrum
