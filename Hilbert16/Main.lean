module

public import Hilbert16.ODE
public import Hilbert16.Flags.Intrinsic.RegistryBound
public import Hilbert16.Flags.RealTransitions
public import Hilbert16.Flags.Intrinsic.TriangularRegistry

@[expose] public section

/-!
# Theorem A

For each degree, the cyclic matching systems of a finite transfer
atlas admit exact elimination. The counting theorem then gives one
bound for every polynomial vector field of at most that degree.
-/

namespace Hilbert16

namespace Interior.Bridge

/-- Exact elimination on the source rings of the transfer atlas. -/
theorem initial_source : InitialElimination sourceRings :=
  initial_of_protocol Flags.RealProfile.transitions.registry.protocol

end Interior.Bridge

/-- A covering atlas with elimination for every cyclic word. -/
theorem atlasElimination (d : ℕ) : AtlasElimination d :=
  Interior.Bridge.elimination d Interior.Bridge.supply_source
    (Interior.Bridge.tests_of_channels (fun _ ha => ha) Interior.Bridge.initial_source)

/-- Theorem A of the manuscript, with the degree chosen before the field. -/
theorem theoremA : TheoremA := theoremA_of_elimination fun d _ => atlasElimination d

/-- The uniform bound also applies at degree zero, by monotonicity. -/
theorem H_finite (d : ℕ) : H d < ⊤ :=
  (H_mono (le_max_right 1 d)).trans_lt ((theoremA_iff.mp theoremA) (max 1 d) (le_max_left 1 d))

/-- The conclusion with degree, the differential equation, and isolation spelled out. -/
theorem ODE.uniform : ODE.Uniform := theoremA

end Hilbert16
