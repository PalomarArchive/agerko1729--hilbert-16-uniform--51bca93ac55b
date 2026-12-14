module

public import Hilbert16.Insertion.UpperEmbedding
public import Hilbert16.Insertion.UnscaledTower

@[expose] public section

/-! Each numerator and denominator on the lower independent
space is the restriction of a differential expression with
only unit divisors on the upper space. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

abbrev UpTerm := Unscaled (C.raisedBox h).ranges ((C.upper W).inputs C.seeds)

variable (T : C.Raised h)

def ExtendsTerm (f : W.Inputs → ℝ) :=
  ∃ g, C.UpTerm h g ∧ f =ᶠ[(C.raisedAxis h).rest.nearby] g ∘ StateGraph.embed T

theorem pivot_term : C.UpTerm h (pivot T) := by
  rw [C.raised_pivot h T]
  exact .input (.inl (.inl (.inl ⟨_,.inl rfl,rfl⟩)))

theorem input_term {f} (hf : f ∈ W.inputs {C.C.H}) : C.ExtendsTerm h T f := by
  rcases hf with (((⟨_,rfl,rfl⟩ | ⟨u,rfl⟩) | ⟨u,hu,rfl⟩) | ⟨a,ha,rfl⟩)
  · refine ⟨_,.input (.inl (.inl (.inl ⟨_,.inr rfl,rfl⟩))),?_⟩
    rw [← GraphRules.preMass_eq (B := X.chart) C.C]
    exact (C.embed_original h T).symm.fun_comp _
  · let V := C.raisedAxis h
    let b := (u.comp (ContinuousLinearMap.fst ℝ _ ℝ)).comp V.e.symm.toContinuousLinearMap
    have hu : C.UpTerm h (b ∘ Prod.snd) := .input (.inl (.inl (.inr ⟨_,rfl⟩)))
    refine ⟨_,hu.add (.constant (-b V.origin)),Eventually.of_forall fun z => ?_⟩
    change u z.2 = b (V.origin + V.e (z.2,T.base z)) + -(b V.origin)
    rw [map_add,add_comm (b V.origin),add_neg_cancel_right]
    exact congrArg (fun t => u t.1) (V.e.symm_apply_apply (z.2,T.base z)).symm
  · exact ⟨_,.input (.inl (.inr ⟨u,hu,rfl⟩)),(C.embed_physical h T).symm.fun_comp u⟩
  exact ⟨_,.input (.inr ⟨a,ha,rfl⟩),(C.embed_physical h T).symm.fun_comp _⟩

theorem extend_term (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {f} (hf : f ∈ W.ring {C.C.H}) : C.ExtendsTerm h T f := by
  change RawTerm (W.inputs {C.C.H}) f at hf
  induction hf with
  | input h' => exact C.input_term h T h'
  | const r => exact ⟨_,.constant r,.rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := ik
    exact ⟨_,ha.add hb,he.add hf⟩
  | neg _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    exact ⟨_,ha.neg,he.neg⟩
  | mul _ _ ih ik =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := ik
    exact ⟨_,ha.mul hb,he.mul hf⟩
  | diff _ u ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨g,hg,ht⟩ := Unscaled.horizontal T (C.pivot_term h T) (C.inputs_core h d w hb) ha u
    refine ⟨_,hg,EventuallyEq.trans ?_ ht⟩
    apply eventually_bind.mpr
    filter_upwards [eventually_bind.mp he] with z hz
    filter_upwards [eventually_eventually_nhds.mpr hz] with y hy
    exact congrArg (fun k : W.Inputs →L[ℝ] ℝ => k u) (EventuallyEq.fderiv_eq hy)

end Hilbert16.Insertion.Vertex.Centre
