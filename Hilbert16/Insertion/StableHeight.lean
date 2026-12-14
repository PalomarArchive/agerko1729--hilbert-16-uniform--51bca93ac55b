module

public import Hilbert16.Insertion.Calibration

@[expose] public section

/-! Vanishing perturbations of the free scales preserve comparison
up to finite iteration of the exponential. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β : Type} {D : System α}

private def heightTest (k : Filter β) (x y : β → ℝ) :=
  ∀ t : ℕ,Below k x y ∨ (∀ᶠ a in k,Real.exp^[t] (y a) < x a)

private theorem liftHeight {k : Filter β} {x y x' y' : β→ℝ}
    (hx : SameHeight k x x') (hy : SameHeight k y y') (h : heightTest k x' y') : heightTest k x y := by
  intro t
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨b,hb⟩ := hy.1
  rcases h (a+(t+b)) with h|h
  · exact .inl ((hx.1.trans h).trans hy.2)
  right
  filter_upwards [ha,hb,h] with z ha hb h
  rw [iterate_add_apply,iterate_add_apply] at h
  exact lt_of_not_ge fun he => h.not_ge (ha.trans (Real.exp_monotone.iterate a
    (he.trans (Real.exp_monotone.iterate t hb))))

namespace System.Vicinity
variable {a : β → α} {k : Filter β} [k.NeBot] (U : D.Vicinity (read D.f ∘ a) k)
  (ha : ∀ᶠ z in k,a z ∈ active D.f)
include U ha

theorem heights : D.f.HeightOrder (map a k) := by
  have ht : Tendsto (D.x ∘ U.σ) k (map D.x atTop) := tendsto_map.comp U.far
  have h (i j : Fin (D.n+1)) : heightTest k (D.M.scale i ∘ a) (D.M.scale j ∘ a) := by
    have H := U.motion ha
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : D.M.dep i
      · exact liftHeight (H.child hi) ((sameHeight_equivalence k).refl _) (ih _ (D.M.child_lt hi))
      clear ih
      induction j using WellFoundedLT.induction with
      | ind j ij =>
        by_cases hj : D.M.dep j
        · exact liftHeight ((sameHeight_equivalence k).refl _) (H.child hj) (ij _ (D.M.child_lt hj))
        refine liftHeight ⟨(U.free_close hi).below,(U.free_close hi).symm.below⟩
          ⟨(U.free_close hj).below,(U.free_close hj).symm.below⟩ ?_
        intro t
        rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 t with ⟨r,hr⟩|h
        · exact .inl ⟨r,ht.eventually hr⟩
        exact .inr (ht.eventually h)
  intro x hx y hy
  obtain ⟨i,hi⟩ := D.M.index.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := D.M.index.surjective ⟨y,hy⟩
  have hi' : D.M.scale i = x := congrArg Subtype.val hi
  have hj' : D.M.scale j = y := congrArg Subtype.val hj
  rw [← hi',← hj']
  exact h i j

end System.Vicinity

end Hilbert16.Insertion
