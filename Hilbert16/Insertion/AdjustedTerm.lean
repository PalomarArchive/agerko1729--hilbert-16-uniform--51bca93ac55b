module

public import Hilbert16.Insertion.Adjusted
public import Hilbert16.Insertion.WorkspaceSegment

@[expose] public section

/-! At a single fixed Taylor depth the comparison holds for
every order of derivative of every restricted field. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}

namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)

include j hξ hpos in
theorem move {f : W.Inputs → ℝ} (hf : Core (W.ranges c) f) (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (f ∘ M.project) := by
  have hu := time N
  have ht := Workspace.along_segment j.old j.fixed (rate_zero j.shift hu hpos)
  refine jets_affine hu ?_ M.project (fun _ => M.project.hasFDerivAt)
  rw [hξ]
  exact Implicit.Jets.move hu j.shift (jets_same (hf.rate j.old hu))
    (jets_same (hf.rate (j.lower_goes.comp Y.box.hits) hu)) (hf.steps hu ht _)

include j d w hb in
theorem error {f : W.Inputs → ℝ} {g : (C.upper W).Inputs → ℝ}
    (hg : Core (C.raisedBox h).ranges g)
    (he : f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T) (n : ℕ) :
    JetTest.Rates atTop (clock N) Y.box.atHit n ((f ∘ M.project) - rebuild T g n ∘ y) := by
  have hf := (C.pivot_term h T).core (C.inputs_core h d w hb)
  have hu := time N
  have hj := j.presence.motion Y.box.hits hu
  have ht := j.lower_goes.comp Y.box.hits
  rw [← C.rest_ranges h] at ht
  obtain ⟨v,hv⟩ := j.bounds
  intro k
  have h₁ := fixed_rate T hf hg N (j.at_ranges.comp Y.box.hits) hj.near (hj.speed k) (j.rates k) hv n
  refine h₁.congr ?_
  filter_upwards [ht.eventually (eventually_bind.mp he)] with i hi
  filter_upwards [(M.project.continuous.tendsto _).eventually hi] with z hz
  change g (StateGraph.embed T ((C.raisedAxis h).unpack (y z)).1) - _ = f (M.project z) - _
  rw [j.split,hz]
  rfl

include j d w hb hξ hpos in
theorem term {f : W.Inputs → ℝ} {g : (C.upper W).Inputs → ℝ}
    (hf : Core (W.ranges c) f) (hg : Core (C.raisedBox h).ranges g)
    (he : f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T) {n : ℕ} (hn : b ≤ n) (k : ℕ) :
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (f ∘ M.project) (rebuild T g n ∘ y) := by
  have hu := time N
  have ht := (hf.pre M.project j.lower_goes).rate (k := k) Y.box.hits hu
  exact jets_trans (j.move hξ hpos hf k) (jets_of_error hu hpos.le ((j.error d w hb hg he n k).weaken hn) ht) hu

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
