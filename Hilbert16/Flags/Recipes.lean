module

public import Hilbert16.Flags.Surrogate

@[expose] public section

/-!
# Finite dependence of a requested root coefficient

Below the chosen exponent ceiling, every new coefficient belongs
to any subring containing the finite input list and the entries
of the inverse Jacobian. Bounds closed under ring operations
therefore need to be supplied only for this list.
-/

noncomputable section
namespace Hilbert16.Flags
open Exponent
namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

def over (n : ℕ) (H : Subring R) : Subring (Series n R) where
  carrier := {x | ∀ a, x.coeff a ∈ H}
  zero_mem' := fun _ => H.zero_mem
  one_mem' := by
    intro a
    rw [← single_zero_one,coeff_single]
    split <;> simp
  add_mem' hx hy := fun a => H.add_mem (hx a) (hy a)
  neg_mem' hx := fun a => H.neg_mem (hx a)
  mul_mem' {x y} hx hy := by
    intro a
    rw [coeff_mul]
    exact H.sum_mem fun p _ => H.mul_mem (hx p.1) (hy p.2)

theorem single_mem_over (H : Subring R) (a : Exponent n) {r : R} (hr : r ∈ H) :
    single a r ∈ over n H := by
  intro b
  rw [coeff_single]
  split <;> simp [hr]

theorem clip_mem_over (H : Subring R) (U : Finset (Exponent n)) (x : Series n R)
    (h : ∀ a ∈ U, x.coeff a ∈ H) : clip U x ∈ over n H :=
  (over n H).sum_mem fun a ha => single_mem_over H a (h a ha)

end Series

namespace Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R] (H : Subring R)

theorem term_mem_over {b : Series n R} {X : I → Series n R} (hb : b ∈ Series.over n H)
    (hx : ∀ i, X i ∈ Series.over n H) (w : List I) : term b X w ∈ Series.over n H := by
  induction w with
  | nil => exact hb
  | cons i w ih => exact (Series.over n H).mul_mem (hx i) ih

variable [Fintype I] (S : Spectrum 1) (J : Matrix I I R) (B : I → List I → Series 1 R)
  {κ : ℝ} {W : Finset (List I)}

theorem surrogate_mem {X : I → Series 1 R} (hj : ∀ i j, J i j ∈ H)
    (hb : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ H)
    (hx : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) (i : I) (a : Exponent 1) :
    (S.surrogate J B κ W X i).coeff a ∈ H := by
  rw [← FiniteSeries.coeff_toSeries,toSeries_surrogate]
  have hd (j) : S.truncate κ (X j) ∈ Series.over 1 H := Series.clip_mem_over _ _ _ (hx j)
  have he : S.residual J B κ W X i ∈ Series.over 1 H := by
    apply (Series.over 1 H).add_mem
    · exact (Series.over 1 H).sum_mem fun j _ =>
        (Series.over 1 H).mul_mem (Series.single_mem_over _ _ (hj i j)) (hd j)
    · exact (Series.over 1 H).sum_mem fun w hw =>
        term_mem_over _ (Series.clip_mem_over _ _ _ (hb i w hw)) hd w
  exact he a

theorem implicitRoot_mem [DecidableEq I] (h : S.Regular B) (hW : S.budget I κ ⊆ W)
    (hj : ∀ i j, J⁻¹ i j ∈ H)
    (hb : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ H) :
    ∀ i, ∀ a ∈ S.below κ, (S.implicitRoot J B i).coeff a ∈ H := by
  let X := S.implicitRoot J B
  have hx := S.implicitRoot_increment J B
  suffices he : ∀ a ∈ S.M, head a < κ → ∀ i, (X i).coeff a ∈ H by
    exact fun i a ha => he a (S.mem_below.mp ha).1 (S.mem_below.mp ha).2 i
  intro a ha
  refine S.tree.isWF.induction (P := fun b => head b < κ → ∀ i, (X i).coeff b ∈ H) ha ?_
  intro p _ ih hp i
  let Y := fun j => S.truncate (head p) (X j)
  have hy : ∀ j, S.Increment (Y j) := fun j => S.increment_truncate (hx j) _
  have hyo (j) : Y j ∈ Series.over 1 H := by
    apply Series.clip_mem_over
    intro q hq
    obtain ⟨hq,hq'⟩ := S.mem_below.mp hq
    exact ih q hq (head_lt_head.mp hq') (hq'.trans hp) j
  have hterm (j : I) (w : List I) (hw : w ∈ S.words I p) :
      (term (B j w) X w).coeff p ∈ H := by
    have hww := hW (S.words_subset_budget hp hw)
    have ht := S.term_strict (h.supports j w) hx hy w (by rintro k rfl; exact h.linear j k)
      (a := p) (fun l q hq => (S.coeff_truncate (hx l).1 (head_lt_head.mpr hq)).symm)
    have hc := S.term_congr₂ (h.supports j w) (S.on_truncate (h.supports j w) κ)
      hy hy w (a := p) (fun q hq => (S.coeff_truncate (h.supports j w)
        (lt_of_le_of_lt (le_of_not_gt (fun hlt => hq.not_gt (head_lt_head.mp hlt))) hp)).symm)
      (fun _ _ _ => rfl)
    have hy' := term_mem_over H (Series.clip_mem_over H _ _ (hb j w hww)) hyo w
    exact (ht.trans hc).symm ▸ hy' p
  change (S.implicitRoot J B i).coeff p ∈ H
  rw [S.implicitRoot_recursion J B h i p]
  exact H.sum_mem fun j _ => H.mul_mem (H.neg_mem (hj i j)) (H.sum_mem (hterm j))

end Spectrum
end Hilbert16.Flags
