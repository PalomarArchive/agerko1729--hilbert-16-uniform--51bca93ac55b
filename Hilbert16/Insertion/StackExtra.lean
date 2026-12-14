module

public import Hilbert16.Insertion.StackGrowth

@[expose] public section

/-! The two independent extensions with their ordinary splittings. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)

namespace Workspace
def paramExtra : W.Extra W.parameter ℝ where
  pref := W.param
  block := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q.1,q.2.1,q.2.2.1),q.2.2.2)
      invFun := fun z => (z.1.1,z.1.2.1,z.1.2.2,z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  first _ := rfl

def slotExtra {β : Type} {E : System β} {T : Slots D E} {U : Set (Space E.f → ℝ)} (h : SlotTower T U) :
    W.Extra (W.widen h) T.V where
  pref := W.slot h
  block := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q.1,q.2.1.1,q.2.2),q.2.1.2)
      invFun := fun z => (z.1.1,(z.1.2.1,z.2),z.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  first _ := rfl

end Workspace

end Hilbert16.Insertion
