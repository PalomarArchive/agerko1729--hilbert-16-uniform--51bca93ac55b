module

public import Hilbert16.Insertion.ApplyChannels
public import Hilbert16.Interior.BridgeFinal

@[expose] public section

/-! Degree-uniform finiteness from individual channel estimates and
initial elimination in the physical algebra. -/

namespace Hilbert16.Interior.Bridge

variable {R : Rings}

theorem theoremA_of_channels {T : Set Atom} (hs : Supply T)
    (ht : ∀ a ∈ T, a.Channels R) (he : InitialElimination R) : TheoremA :=
  theoremA_of_tests hs (tests_of_channels ht he)

theorem theoremA_of_transfer_channels (ht : ∀ a ∈ transfers, a.Channels R)
    (he : InitialElimination R) : TheoremA :=
  theoremA_of_channels supply_transfers ht he

end Hilbert16.Interior.Bridge
