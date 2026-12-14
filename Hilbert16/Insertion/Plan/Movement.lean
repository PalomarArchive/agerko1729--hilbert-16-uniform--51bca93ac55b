module

public import Hilbert16.Insertion.Plan.Segment
public import Hilbert16.Insertion.Plan.MoveBound

@[expose] public section

/-! Certified graphs preserve negligible movement in the ordinary variables. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}


variable {ι : Type*} {l : Filter ι} {τ : ι → ℕ} {x : ι → X.points}
  (hb hs) (b : K.WidthRules) (ht : Tendsto τ l atTop)
  (he : Horizontal (L.pull ht) x (X.box.atHit ∘ τ))
include hb hs b he

theorem movement (h : u.Certified) :
    Horizontal (L.pull ht) (u.p ∘ x) (u.p ∘ X.box.atHit ∘ τ) := by
  have hy := X.box.hits.comp ht
  have hx := he.goes hy
  constructor
  · have ha := u.agree.filter_mono X.box.ranges_le_nearby
    filter_upwards [hx.eventually ha,hy.eventually ha,he.free] with i hi hj hf
    exact (congrArg Prod.fst hi).trans ((congrArg X.graph.free hf).trans (congrArg Prod.fst hj).symm)
  · refine he.along hy ((h.trace.analytic.filter_mono X.box.ranges_le_nearby).mono
      fun _ hi => hi.differentiableAt) ?_
    exact near_velocity hb hs b (ht.comp (Reexpansion.base l (Horizontal.span x (X.box.atHit ∘ τ)))) he.inside h

theorem address_movement (h : u.Certified) :
    Horizontal (L.pull ht) (u.address ∘ x) (u.address ∘ X.box.atHit ∘ τ) :=
  (movement hb hs b ht he h).map u.W.original (fun _ _ he => congrArg u.W.project he)

end View
end Hilbert16.Insertion
