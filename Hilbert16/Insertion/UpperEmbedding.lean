module

public import Hilbert16.Insertion.UpperContact

@[expose] public section

/-! The upper and lower physical inputs agree as full germs
after restriction to the enlarged derivative centre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

variable (T : C.Raised h)

theorem embed_original : (C.upper W).original ∘ StateGraph.embed T =ᶠ[(C.raisedAxis h).rest.nearby]
    StateGraph.embed C.C ∘ W.original := by
  filter_upwards [C.centre_time h T] with z he
  change (C.upper W).original ((C.raisedAxis h).put (z,T.base z)) = _
  rw [C.raised_put h,C.raise_original,he]; rfl

theorem embed_physical : (C.upper W).physical ∘ StateGraph.embed T =ᶠ[(C.raisedAxis h).rest.nearby]
    W.physical := by
  filter_upwards [C.embed_original h T,(C.original_near h).eventually C.agree] with z he hz
  refine Prod.ext rfl ?_
  have ha : X.graph.state ((C.upper W).original (StateGraph.embed T z)) = C.H.state (W.original z) :=
    (congrArg X.graph.state he).trans (congrArg Prod.snd hz).symm
  refine congrArg W.slots.split.symm (Prod.ext ha ?_)
  change ((C.raisedAxis h).put (z,T.base z)).2.2.1 = z.2.2.1
  rw [C.raised_put h]; rfl

def seeds : X.fields := {pivot C.C,GraphRules.preMass (B := X.chart) C.C}

theorem seed_core (d : K.Differential) (w : K.WidthRules) : ∀ f ∈ C.seeds, Core X.box.ranges f := by
  rintro _ (rfl|rfl)
  · exact C.pivot_core d w
  exact C.premass_core d w

theorem seed_calc (L : HitFloor) : ∀ f ∈ C.seeds, Calculated X.chart L {F} f := by
  have hf : Calculated X.chart L {F} F := .input rfl
  have ha := K.analytic X.graph X.good C.field
  rintro _ (rfl|rfl)
  · exact hf.pivot C.C ha
  exact hf.mass C.C ha

theorem inputs_core (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state) :
    ∀ f ∈ (C.upper W).inputs C.seeds, Core (C.raisedBox h).ranges f := by
  rw [C.raised_ranges h]
  exact (C.upper W).core hb (C.seed_core d w) c

end Hilbert16.Insertion.Vertex.Centre
