module

public import Hilbert16.Flags.Intrinsic.AffineInput
public import Hilbert16.Flags.Intrinsic.Rules

@[expose] public section

/-! Mark the initial chart with exactly the fields supplied by
the tested transfer inputs. The protocol replays those fields on
all affine enlargements without further hypotheses. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {s : Set B.Scalar}

def Enlarges.unmark (P : (G.mark s).Enlarges H) : G.Enlarges H :=
  ⟨P.first,P.second,P.fill,P.affine,P.reshape,P.inputs,P.base,P.index,P.nodes,P.track⟩

abbrev supplied (G : StateGraph D B) := G.mark ↑G.sourceRing

lemma Linked.source_supplied {bg} (h : G.Linked bg) : G.sourceRing ≤ G.supplied.chart.generated.full :=
  h.source_full (fun _ hf => G.supplied.chart.generates.seeds _ hf)

lemma Protocol.replays_affine (F : Protocol) (h : G.AffineState) : F.Replays G.supplied := by
  intro β E J H P
  let V := P.unmark
  obtain ⟨R,bg,hr,hh,hc⟩ := F.initial (V.affine_state h)
  obtain ⟨Q⟩ := V.covered
  exact ⟨R,hr,F.receives hr (fun _ hf => hc (Source.covered hf hh Q))⟩

theorem Protocol.good_initial (F : Protocol) (ht : D.Total) :
    F.Good (StateGraph.initial D ht).supplied :=
  ⟨carries_initial ht _,F.replays_affine ⟨ContinuousLinearMap.id ℝ _,0,.of_forall (fun _ => (add_zero _).symm)⟩⟩

end Hilbert16.Insertion.StateGraph
