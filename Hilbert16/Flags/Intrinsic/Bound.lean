module

public import Hilbert16.Flags.Intrinsic.Initial
public import Hilbert16.Flags.Intrinsic.Complete
public import Hilbert16.Interior.SectorSupply

@[expose] public section

/-! The finite atlas and the recorded elimination program reduce
the uniform limit-cycle bound to analytic presentations on affine
states and their regular implicit restrictions. -/

namespace Hilbert16.Interior.Bridge
open Insertion

theorem supply_source : Supply {a | a.Channels sourceRings} :=
  Links.separated.supply_source

theorem theoremA_of_protocol (F : StateGraph.Protocol) : TheoremA :=
  theoremA_of_channels supply_source (fun _ ha => ha) (initial_of_protocol F)

theorem theoremA_of_recipe (F : StateGraph.Recipe) : TheoremA := theoremA_of_protocol F.protocol

end Hilbert16.Interior.Bridge
