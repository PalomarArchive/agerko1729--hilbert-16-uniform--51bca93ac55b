module

public import Hilbert16.Insertion.SurfaceBound

@[expose] public section

/-! The square system uses the original coordinates.
The inverse estimate is needed for subsequent corrections that
leave those coordinates fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

namespace Surface
variable (s : v.Surface) {D : Box} (q : v.W.Inputs →L[ℝ] D.X × D.Y)

def Square := ∃ J : ℕ → ((D.X × D.Y) × s.E) →L[ℝ] v.W.Inputs,
    L.Moderate J ∧ ∀ᶠ i in atTop, LeftInverse (J i) (s.matrix q (v.p (X.box.atHit i))) ∧
      RightInverse (J i) (s.matrix q (v.p (X.box.atHit i)))

include hb hs

theorem square {T : D.Change X.box} {M : HitFloor} (hr : Conditioned T M)
    (hm : L.Visible (M.r ∘ T.σ)) (b : D.X × D.Y)
    (he : (fun z => q (v.p z) + b) =ᶠ[X.box.nearby] T.map) : s.Square q := by
  obtain ⟨j,hj,hi⟩ := hr.estimates
  refine ⟨_,s.estimates hb hs q j (hj.transfer hm) hr.rank_eq ?_⟩
  filter_upwards [X.box.hits.eventually (eventually_bind.mp he),hi,
    X.box.hits.eventually (v.trace.analytic.filter_mono X.box.ranges_le_nearby)] with i he hi hp
  have hd := ((q.hasFDerivAt.comp _ hp.differentiableAt.hasFDerivAt).add_const b).fderiv
  change fderiv ℝ (fun z => q (v.p z) + b) _ = _ at hd
  rw [EventuallyEq.fderiv_eq he] at hd
  rw [← hd]
  exact hi.2

end Surface
end View

variable {T : Y.fields} {R : B.box.Change Y.box}

theorem Program.square (p : Program K B L S Y T R.σ R.map) (h : Conditioned R L)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    ∃ v : View B S Y (L.pull R.inc.tendsto_atTop) T, ∃ s : v.Surface,
      View.Walk B S hb hs (View.start B S L) v R.σ R.map ∧ v.address =ᶠ[Y.box.nearby] R.map ∧
        s.Square (D := B.box) v.W.original := by
  obtain ⟨v,hv,he,⟨s⟩⟩ := p.surface hb hs
  refine ⟨v,s,hv,he,s.square hb hs _ h (L.pull R.inc.tendsto_atTop).visible_r 0 ?_⟩
  exact he.mono fun _ hz => (add_zero _).trans hz

end Hilbert16.Insertion
