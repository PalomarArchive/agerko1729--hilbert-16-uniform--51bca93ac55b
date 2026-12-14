module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Insertion.Certificate.Steps
public import Hilbert16.Insertion.RawBound

@[expose] public section

/-! Certified terms retain their power bound under negligible horizontal movement. -/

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

theorem near_bound {f : X.box.Scalar} (h : Insertion.Certified (D:=X.chart) K (u.W.ring S) L u.p f) :
    (L.pull ht).Moderate (f ∘ x) := by
  obtain ⟨a,ha,c,hc,hd,hc',heq⟩ := h
  have hy := X.box.hits.comp ht
  have hx := he.goes hy
  obtain ⟨M,hM⟩ := (RawTerm.core ha (u.W.core hb hs u.c)).value
  have hu : (L.pull ht).Moderate (a ∘ u.p ∘ x) :=
    Floor.moderate_of_bounded ((u.goes.comp hx).eventually hM)
  obtain ⟨N,hN⟩ := (RawTerm.core hc (u.W.core hb hs u.c)).value
  have hh : X.box.BoundedValues (c ∘ u.p) :=
    bounded_slice (M:=N) ((u.goes.comp (X.box.slice_limit X.box.b)).eventually hN)
  have hdiff := b.slope (.intro X.graph X.good hc') hh
  have hv := visible_near (hd.visible.pull ht) (he.move hy hdiff)
  refine (hu.mul hv.inverse).congr ?_
  filter_upwards [hx.eventually (heq.filter_mono X.box.ranges_le_nearby)] with i hi
  exact (div_eq_mul_inv _ _).symm.trans hi.symm

theorem near_velocity (h : u.Certified) : (L.pull ht).Moderate (fderiv ℝ u.p ∘ x) :=
  Floor.moderate_operator (fun d =>
    Floor.moderate_coords (fun a => near_bound hb hs b ht he (h.trace.coordinates a d)))

end View
end Hilbert16.Insertion
