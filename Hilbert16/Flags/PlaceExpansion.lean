module

public import Hilbert16.Flags.HeadExpansion

@[expose] public section

/-! Prefixing a convergent expression with a fixed parent. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Generated
open Exponent
variable {n : ℕ} {E K P I α : Type*} [RCLike K]

namespace Generators
variable (A : Generators n P I) (h : ℝ)

def place : Generators (n+1) P I :=
  ⟨fun p => cons h (A.shift p),fun i => cons 0 (A.step i),
    fun i => lt_iff.mpr (.inr ⟨rfl,by simpa using A.pos i⟩)⟩

theorem advance_place (w : List I) : (A.place h).advance w = cons 0 (A.advance w) := by
  induction w with
  | nil => exact cons_zero.symm
  | cons i w ih =>
    change cons 0 (A.step i) + (A.place h).advance w = cons 0 (A.step i + A.advance w)
    rw [ih,← cons_add,add_zero]

theorem index_place (u : P × List I) : (A.place h).index u = cons h (A.index u) := by
  change cons h (A.shift u.1) + (A.place h).advance u.2 = cons h (A.shift u.1 + A.advance u.2)
  rw [advance_place,← cons_add,add_zero]

theorem read_place [Fintype P] (χ : Character (n+1) α K) (F : P → Space E I K → K)
    (y : E) (t : α) :
    (A.place h).read χ F y t = χ (.ofAdd (cons h 0)) t * A.read (remaining χ) F y t := by
  unfold read
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [split_character χ ((A.place h).shift p),Pi.mul_apply,mul_assoc]
  simp only [place,head_cons,tail_cons]
  rfl

theorem terms_place [Fintype P] [Fintype I] (k : ℝ) (a : Exponent n) :
    (A.place h).terms (cons k a) = if h=k then A.terms a else ∅ := by
  ext u
  rw [mem_terms,index_place]
  by_cases he : h = k
  · subst k
    simp only [ite_true,mem_terms]
    exact ⟨fun h => by simpa using congrArg tail h,fun h => by rw [h]⟩
  simp only [ite_eq_right he,Finset.notMem_empty,iff_false]
  exact fun h => he (congrArg head h)

end Generators

namespace Expansion
variable [NormedAddCommGroup E] [NormedSpace K E] [Fintype P] [Fintype I]
  {b : E} {F : P → Space E I K → K} (T : Expansion b F) (A : Generators n P I)

theorem array_place (h k : ℝ) (a : Exponent n) :
    (T.array (A.place h)).coeff (cons k a) = if h=k then (T.array A).coeff a else 0 := by
  by_cases he : h = k
  · rw [ite_eq_left he]
    apply (AnalyticGerm.of_eq (T.center _ _) (T.center _ _)).mpr
    simp only [coeff,Generators.terms_place,ite_eq_left he]
    rfl
  rw [ite_eq_right he]
  apply (AnalyticGerm.of_eq_zero (T.center _ _)).mpr
  simp [coeff,Generators.terms_place,he]

theorem array_empty [IsEmpty P] : T.array A = 0 := by
  refine Series.ext fun a => (AnalyticGerm.of_eq_zero (T.center _ _)).mpr ?_
  have he : A.terms a = ∅ := by ext u; exact isEmptyElim u.1
  simp [coeff,he]

end Expansion
end Hilbert16.Flags.Generated
