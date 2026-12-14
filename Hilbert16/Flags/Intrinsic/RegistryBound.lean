module

public import Hilbert16.Flags.Intrinsic.Registry
public import Hilbert16.Flags.Intrinsic.AxisRegistry
public import Hilbert16.Flags.Intrinsic.Bound

@[expose] public section

namespace Hilbert16.Interior.Bridge

theorem theoremA_of_registry (R : Insertion.StateGraph.Registry) : TheoremA :=
  theoremA_of_protocol R.protocol

theorem theoremA_of_axisRegistry (R : Insertion.StateGraph.AxisRegistry) : TheoremA :=
  theoremA_of_protocol R.protocol

end Hilbert16.Interior.Bridge
