module

public import Hilbert16.Insertion.WorkspaceAdd

@[expose] public section

/-! The independent projections compose literally. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace Workspace.Prefix
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {u : Workspace B D} {v : Workspace B E} {w : Workspace B F}

def same (u : Workspace B D) : u.Prefix u where
  drop := ContinuousLinearMap.id ℝ _
  onto := surjective_id
  original _ := rfl
  ordinary := ContinuousLinearMap.id ℝ _
  state _ := rfl
  ambient := Slots.empty D
  old _ := rfl
  widths _ h := h

def append (h : u.Prefix v) (k : v.Prefix w) : u.Prefix w where
  drop := h.drop.comp k.drop
  onto := h.onto.comp k.onto
  original z := (h.original _).trans (k.original z)
  ordinary := h.ordinary.comp k.ordinary
  state z := (h.state _).trans (congrArg h.ordinary (k.state z))
  ambient := h.ambient.append k.ambient
  old z := (h.old _).trans (congrArg h.ambient.old (k.old z))
  widths f hf := k.widths _ (h.widths f hf)

end Workspace.Prefix
end Hilbert16.Insertion
