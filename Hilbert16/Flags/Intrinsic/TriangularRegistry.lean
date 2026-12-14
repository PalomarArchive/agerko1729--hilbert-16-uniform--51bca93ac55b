module

public import Hilbert16.Flags.Intrinsic.RecordSolve

@[expose] public section

/-! The real chart protocol reduces to closure of the
saved complex profiles under regular transitions. -/

namespace Hilbert16.Flags.RealProfile

noncomputable def Transitions.registry (h : Transitions) : Insertion.StateGraph.AxisRegistry where
  valid := fun P s => P.Realized s
  tests := Insertion.StateGraph.Folio.Realized.tests
  start := Insertion.StateGraph.Folio.Realized.start
  solve := Insertion.StateGraph.Folio.Realized.solve h

end Hilbert16.Flags.RealProfile
