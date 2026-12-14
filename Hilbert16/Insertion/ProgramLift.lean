module

public import Hilbert16.Insertion.ProgramSigned
public import Hilbert16.Insertion.SimpleRoot

@[expose] public section

/-! Record the lift of a visible simple equation as one insertion
and one ordinary solve. Any requested input fields can be retained. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y : Vertex K} {S T : X.fields} {U V : Y.fields} {L : HitFloor}
  {σ : ℕ → ℕ} {g : Y.points → X.points}

namespace Program
variable (h : Program K X L S Y U σ g)
include h

theorem before (hi : ∀ f ∈ S, Calculated X.chart L T f) : Program K X L T Y U σ g :=
  append (σ := id) (τ := σ) (g := id) (p := g) strictMono_id (.evaluate _ _ _ _ hi) h

theorem after (hs : StrictMono σ) (hi : ∀ f ∈ V, Calculated Y.chart (L.pull hs.tendsto_atTop) U f) :
    Program K X L S Y V σ g :=
  append hs h (.evaluate _ _ _ _ hi)

theorem restrict (he : V ⊆ U) : Program K X L S Y V σ g :=
  h.after h.reads.inc fun _ hf => .input (he hf)

end Program

variable {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {A : B.Axis} {F : B.Scalar} {J : HitFloor} {P : GraphLift G (clock J)}

theorem GraphSolution.program (V : GraphSolution P A F) (W : K.WidthRules)
    (hg : K.good G) (hh : K.good V.H) (ht : K.Section P.graph V.H V.C)
    (S : Set B.Scalar) (hf : Calculated G.chart L S F)
    (hw : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    Program K (Vertex.of hg) L S (Vertex.of hh) (pulled S V.project) P.σ V.project := by
  let T := insert F S
  let Q := insert P.liftWidth (pulled T P.old)
  let D := L.pull P.inc.tendsto_atTop
  have hp := (W.insert G hg J P).1
  have ha : Calculated P.graph.chart D Q (F ∘ P.old) := .input (Or.inr ⟨F,Or.inl rfl,rfl⟩)
  have hb : Calculated P.graph.chart D Q P.liftWidth := .input (Or.inl rfl)
  have he : Calculated P.graph.chart D Q (P.variableTarget F V.ε) :=
    (Calculated.ring _ _ _).ring.sub_mem ha ((Calculated.constant V.ε).mul hb)
  have h₁ := Program.slot (Vertex.of hg) L T P hp hw
  have h₂ := Program.root (Vertex.of hp) D Q he ht.solves (ZeroGraph.anchor V.C V.equation)
    hh (eventually_bind.mpr V.nearby) ht.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (V := pulled S V.project) ?_).before ?_
  · rintro f ⟨u,hu,rfl⟩
    exact ⟨u ∘ P.old,Or.inr ⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu

end Hilbert16.Insertion
