module

public import Hilbert16.Insertion.SurfaceSystem
public import Hilbert16.Insertion.FibreCorrect

@[expose] public section

/-! The augmented square matrix supplies the correction directions.
The exponent and the original input projection are fixed before
any Taylor depth is selected. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

namespace Surface
variable (s : v.Surface) (h : s.Square (D := B.box) v.W.original)
include h

theorem directions :
    ∃ j : ℕ → s.E →L[ℝ] v.W.Inputs, L.Moderate j ∧ ∀ᶠ i in atTop,
      (∀ u, v.W.original (j i u) = 0) ∧ (fderiv ℝ s.F (v.p (X.box.atHit i))).comp (j i) = ContinuousLinearMap.id ℝ s.E := by
  obtain ⟨J,hJ,h⟩ := h
  let j := fun i => (J i).comp (ContinuousLinearMap.inr ℝ B.points s.E)
  refine ⟨j,Floor.moderate_operator (fun u => hJ.apply (Floor.moderate_const (0,u))),?_⟩
  filter_upwards [h] with i hi
  have ht (u : s.E) := hi.2 (0,u)
  exact ⟨fun u => congrArg Prod.fst (ht u),ContinuousLinearMap.ext (fun u => congrArg Prod.snd (ht u))⟩

theorem correct {ι : Type*} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    (N : Floor l) (hv : N.Visible (L.r ∘ σ)) {g : ι → v.W.Inputs → s.E}
    (hg : v.W.Approaches N (v.p ∘ X.box.atHit ∘ σ) s.F g) :
    ∃ p : ι → v.W.Inputs, N.Negligible (fun i => p i - v.p (X.box.atHit (σ i))) ∧ ∀ᶠ i in l,
      v.W.original (p i) = v.address (X.box.atHit (σ i)) ∧ g i (p i) = 0 := by
  obtain ⟨j,hj,hj'⟩ := s.directions h
  exact v.W.correct s.core (v.goes.comp (X.box.hits.comp hσ)) ((hj.pull hσ).transfer hv) (hσ.eventually hj') hg
end Surface

end View
end Hilbert16.Insertion
