module

public import Hilbert16.Interior.LinkSupply
public import Hilbert16.Interior.SectorBeyondG
public import Hilbert16.Interior.SectorBeyondH

@[expose] public section

/-! # Channel estimates for every label of the finite atlas

Only initial elimination in the mobile ring remains as an input to the
degree-uniform bound in this reduction.
-/

namespace Hilbert16.Interior

theorem Links.separated : Links.Separated where
  action := by
    intro Q n E up p f he hf
    exact Links.Action.beyondG up he hf
  annulus := by
    intro Q m n S E β p f hs he hb hf
    exact Links.Action.beyondH hs he hb hf

theorem Bridge.supply_channels : Bridge.Supply {a | a.Channels Bridge.mobileRings} :=
  Links.separated.supply

theorem Bridge.theoremA_of_initial_elimination (h : Bridge.InitialElimination Bridge.mobileRings) : TheoremA :=
  Links.separated.theoremA h

end Hilbert16.Interior

