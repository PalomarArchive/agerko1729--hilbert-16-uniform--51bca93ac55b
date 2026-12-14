module

public import Hilbert16.Flags.Intrinsic.Start
public import Hilbert16.Flags.Intrinsic.Inputs
public import Hilbert16.Insertion.Plan.Initial

@[expose] public section

/-! Graph elimination applies at an initial chart marked with its
displaced source fields. Their derivatives belong to the same ring. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Interior.Bridge
open Elimination Box Insertion

theorem initial_of_protocol (F : StateGraph.Protocol) : InitialElimination sourceRings := by
  let d := F.differential
  let w := F.widthRules
  let J := GraphRules.withCore d w
  have D : J.Differential := GraphRules.withCore_differential d w
  have W : J.WidthRules := GraphRules.withCore_width d w
  have P : J.Parameters := GraphRules.withCore_parameters d w F.parameters
  have H := Vertex.feedback W P (Vertex.reopening D W P (fun X => X.good.2))
  intro n z C g hg
  let G := (baseGraph C).supplied
  have ha : J.good G := ⟨F.good_initial (System.total_start C),
    Core.clm (ContinuousLinearMap.snd ℝ C.box.X C.box.Y) tendsto_snd⟩
  have hb : g ∈ J.algebra G.chart := (StateGraph.linked_initial (System.total_start C)).source_supplied hg
  exact ⟨id,strictMono_id,g,Or.inr ⟨Vertex.calculus W H,_,_,G,ha,hb⟩,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩

end Hilbert16.Interior.Bridge
