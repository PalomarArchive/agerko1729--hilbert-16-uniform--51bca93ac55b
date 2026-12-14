module

public import Hilbert16.Insertion.First.Solve
public import Hilbert16.Insertion.ProgramSimple

@[expose] public section

/-! Keep the inserted width as a recorded field when solving
a visible transverse equation on its graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace GraphSolution
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis}
    {L : HitFloor} {P : GraphLift X.graph (clock L)} (V : GraphSolution P A F)
    (d : K.Differential) (w : K.WidthRules) (hg : K.good V.H) (hz : K.Section P.graph V.H V.C)

abbrev width := P.liftWidth ∘ V.embed

theorem width_hit : V.width ∘ (P.axis A).rest.atHit =ᶠ[atTop] L.r ∘ P.σ :=
  ((ZeroGraph.anchor V.C V.equation).and P.insert.hit).mono fun _ h => (congrArg _ h.1).trans h.2.2

include d w hg hz in
theorem embed_affine : AffineCore (P.axis A).rest.ranges V.embed :=
  AffineCore.projection (X := Vertex.of (w.insert X.graph X.good L P).1) (Y := Vertex.of hg)
    d w hz.pull (ZeroGraph.goes V.C) (.id ℝ _) (fun _ => rfl)

include w hg hz in
theorem width_joint : JointFactor V.H.chart V.width := by
  have hu := (w.insert X.graph X.good L P).2.1
  have hv := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull P.insert.mono
  exact JointFactor.of_signed hv (.intro V.H hg (hz.pull _ hu))

include w hg hz in
set_option maxHeartbeats 600000 in
theorem program_width {J : HitFloor} {S : X.fields} (hf : Calculated X.chart J S F)
    (hw : (J.pull P.inc.tendsto_atTop).Visible (V.width ∘ (P.axis A).rest.atHit)) :
    Program K X J S (Vertex.of hg) (insert V.width (pulled S V.project)) P.σ V.project := by
  have ht := hw.congr ((ZeroGraph.anchor V.C V.equation).mono fun _ h => congrArg P.liftWidth h)
  let T := insert F S
  let Q := insert P.liftWidth (pulled T P.old)
  let D := J.pull P.inc.tendsto_atTop
  have hp := (w.insert X.graph X.good L P).1
  have ha : Calculated P.graph.chart D Q (F ∘ P.old) := .input (Or.inr ⟨F,Or.inl rfl,rfl⟩)
  have hb : Calculated P.graph.chart D Q P.liftWidth := .input (Or.inl rfl)
  have he : Calculated P.graph.chart D Q (P.variableTarget F V.ε) :=
    (Calculated.ring _ _ _).ring.sub_mem ha ((Calculated.constant V.ε).mul hb)
  have h₁ := Program.slot X J T P hp ht
  have h₂ := Program.root (Vertex.of hp) D Q he hz.solves (ZeroGraph.anchor V.C V.equation)
    hg (eventually_bind.mpr V.nearby) hz.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (Y := Vertex.of hg) (V := insert V.width (pulled S V.project)) ?_).before ?_
  · rintro f (rfl|⟨u,hu,rfl⟩)
    · exact ⟨P.liftWidth,Or.inl rfl,rfl⟩
    exact ⟨u ∘ P.old,Or.inr ⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu

end GraphSolution
end Hilbert16.Insertion
