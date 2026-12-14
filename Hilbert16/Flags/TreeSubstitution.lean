module

public import Hilbert16.Flags.ComposeValue

@[expose] public section

/-!
# Substitution at successive parents

At a fixed parent, remove the zero child and Taylor-expand in
the strictly positive current increments. The Taylor coefficient
at each word is itself computed recursively on the zero children.
Negative lower exponents in positive current increments are
permitted. No uniform lower bound across parents is used.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent
variable {n : ℕ} {I R : Type*} [Fintype I] [CommRing R]

theorem Spectrum.exists_common (X : I → Series n R) (h : ∀ i, (X i).Positive) :
    ∃ S : Spectrum n, ∀ i, S.Increment (X i) := by
  let U := ⋃ i, (X i).support
  have hs : TreeSupport U := by
    simpa [U] using TreeSupport.biUnion finite_univ (fun i _ => (X i).tree)
  have hp (a) (ha : a ∈ U) : 0 ≤ a := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact ((h i).pos hi).le
  refine ⟨Spectrum.generate U hs hp,fun i => ⟨?_,h i⟩⟩
  exact fun _ ha => AddSubmonoid.subset_closure (mem_iUnion_of_mem i ha)

namespace Series

theorem nonnegative_iff_children (x : Series (n+1) R) :
    x.Nonnegative ↔ (∀ b < 0, x.child b = 0) ∧ (x.child 0).Nonnegative := by
  refine ⟨fun h => ⟨fun _ hb => h.negative_child hb,h.zero_child⟩,?_⟩
  rintro ⟨h₁,h₂⟩ a ha
  have he : x.coeff a = (x.child (head a)).coeff (tail a) := by simp
  rw [he]
  rcases Exponent.lt_iff.mp ha with hh | ⟨hh,ht⟩
  · rw [h₁ _ hh,coeff_zero]
  · rw [hh,head_zero]
    exact h₂ _ ht

def increments (x : Series (n+1) R) : Series 1 (Series n R) :=
  x.outer - single 0 (x.child 0)

theorem Nonnegative.increments_pos {x : Series (n+1) R} (h : x.Nonnegative) :
    x.increments.Positive := by
  intro a ha
  rw [increments,coeff_sub,coeff_outer,coeff_single]
  rcases ha.eq_or_lt with rfl | hlt
  · simp
  · rw [ite_eq_right hlt.ne,h.negative_child (head_lt_head.mpr hlt),sub_zero]

def current (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) : Spectrum 1 :=
  (Spectrum.exists_common (fun i => (X i).increments) (fun i => (h i).increments_pos)).choose

theorem current_inc (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (i : I) :
    (current X h).Increment (X i).increments :=
  (Spectrum.exists_common (fun i => (X i).increments) (fun i => (h i).increments_pos)).choose_spec i

variable {A : Type*} (jet : A → List I → A) (ordinary : A → R)

def treeApply : {n : ℕ} → (X : I → Series n R) → (∀ i, (X i).Nonnegative) → A → Series n R
  | 0, _, _, f => single 0 (ordinary f)
  | _+1, X, h, f => flatten ((current X h).compose
      (fun w => treeApply (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f w))
      (fun i => (X i).increments))

theorem treeApply_succ (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (S : Spectrum 1) (hs : ∀ i, S.Increment (X i).increments) :
    (treeApply jet ordinary X h f).outer = S.compose
      (fun w => treeApply jet ordinary (fun i => (X i).child 0)
        (fun i => (h i).zero_child) (jet f w)) (fun i => (X i).increments) := by
  rw [treeApply,outer_flatten]
  exact (current X h).evaluate_independent S (fun _ => (current X h).on_single _)
    (current_inc X h) (fun _ => S.on_single _) hs

theorem treeApply_child (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (S : Spectrum 1) (hs : ∀ i, S.Increment (X i).increments) (a : ℝ) :
    (treeApply jet ordinary X h f).child a = ∑ w ∈ S.words I (rate a),
      treeApply jet ordinary (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f w) *
        ((w.map (fun i => (X i).increments)).prod).coeff (rate a) := by
  change (treeApply jet ordinary X h f).outer.coeff (rate a) = _
  rw [treeApply_succ jet ordinary X h f S hs,Spectrum.compose_coeff]

theorem treeApply_child_zero (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A) :
    (treeApply jet ordinary X h f).child 0 =
      treeApply jet ordinary (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f []) := by
  change (treeApply jet ordinary X h f).outer.coeff 0 = _
  rw [treeApply_succ jet ordinary X h f _ (current_inc X h),
    Spectrum.compose_zero _ _ _ (current_inc X h)]

theorem treeApply_nonnegative (X : I → Series n R) (h : ∀ i, (X i).Nonnegative) (f : A) :
    (treeApply jet ordinary X h f).Nonnegative := by
  induction n generalizing f with
  | zero =>
    intro a ha
    exact (ha.ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    apply (nonnegative_iff_children _).mpr
    refine ⟨fun b hb => ?_,?_⟩
    · change (treeApply jet ordinary X h f).outer.coeff (rate b) = 0
      rw [treeApply_succ jet ordinary X h f _ (current_inc X h)]
      exact (current X h).on_nonnegative ((current X h).evaluate_on _ _) _ (head_lt_head.mp hb)
    · rw [treeApply_child_zero]
      exact ih _ _ _

theorem treeApply_coeff_zero (X : I → Series n R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (he : ∀ g, jet g [] = g) : (treeApply jet ordinary X h f).coeff 0 = ordinary f := by
  induction n with
  | zero => simp [treeApply]
  | succ n ih =>
    rw [← cons_zero (n := n),← coeff_child,treeApply_child_zero,he]
    exact ih _ _

end Series
end Hilbert16.Flags
