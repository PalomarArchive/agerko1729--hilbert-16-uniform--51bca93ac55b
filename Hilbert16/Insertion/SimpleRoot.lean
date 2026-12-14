module

public import Hilbert16.Insertion.ZeroGraph
public import Hilbert16.Flags.GraphCenter

@[expose] public section

/-! A simple lift with its original derivative estimate determines
a regular graph equation on the full chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.ZeroGraph
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)

abbrev central : A.rest.Scalar := fun z => C.box.root (z,0)

theorem root {c : ℝ} (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    A.RootGraph F (central C) :=
  ⟨C.limit.comp (tendsto_id.prodMk tendsto_const_nhds),
    (large C).mono fun _ hs => (C.box.analytic_root _ hs).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
    eventually_bind.mpr (vanishes C),hz,c,hc,A.jets_limit hd⟩

end Hilbert16.Insertion.ZeroGraph
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable {α : Type} {M : System α} {B : Box} {A : B.Axis} {F : B.Scalar}

structure Section (K : GraphRules) (G : StateGraph M B) (H : StateGraph M A.rest) (C : A.Simple F) : Prop where
  solves : A.RootGraph F (ZeroGraph.central C)
  pull : ∀ f ∈ K.algebra G.chart, f ∘ ZeroGraph.embed C ∈ K.algebra H.chart

end Hilbert16.Insertion.GraphRules
