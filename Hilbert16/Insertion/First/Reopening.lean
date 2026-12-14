module

public import Hilbert16.Insertion.First.Rescale
public import Hilbert16.Insertion.First.Promote
public import Hilbert16.Insertion.First.Replays
public import Hilbert16.Insertion.Plan.Close
public import Hilbert16.Insertion.ProgramRecursive

@[expose] public section

/-! # Full elimination for differential graph algebras

The finite replay treats the bounded and escaped visible
centre. A negligible plan contributes a reduced set of
exact rows and bounded controls for its remaining equations.
Both constructions restore the original dimension. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (h : ∀ X : Vertex K, Core X.box.ranges X.graph.state)
include d w a h

theorem reopening : Reopening K where
  bounded _ I hf _ _ ht := I.rescale d w a (h _) (Centre.replays d w a) hf ht
  escape _ I _ hw hm _ _ _ he := I.promote d w a (h _) (Centre.replays d w a) hw hm he
  narrow C _ hw hm _ _ _ P := Centre.close_plan (C := C) d w a (h _) hw hm P

theorem elimination (X : Vertex K) {F : X.box.Scalar} (hf : F ∈ K.algebra X.chart) : ¬ X.box.Isolated F :=
  Vertex.exact w (feedback w a (reopening d w a h)) X hf

end Hilbert16.Insertion.Vertex

