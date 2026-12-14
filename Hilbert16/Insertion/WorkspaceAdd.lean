module

public import Hilbert16.Insertion.WorkspaceMap

@[expose] public section

/-! Appending independent widths and ordinary parameters to a
common working space. The projections use no new equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Flags
variable {K : GraphRules} {B : Vertex K} {α β : Type} {D : System α} {E : System β}

abbrev start (B : Vertex K) : Workspace B B.system :=
  ⟨Slots.empty B.system,∅,.empty _,Fin 0 → ℝ⟩

variable (W : Workspace B D)

abbrev parameter : Workspace B D := ⟨W.slots,W.widths,W.tower,W.P × ℝ⟩

def paramOrd : W.parameter.Ord →L[ℝ] W.Ord :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.fst ℝ _ _))

def param : W.Prefix W.parameter where
  drop := (ContinuousLinearMap.id ℝ _).prodMap W.paramOrd
  onto := fun z => ⟨(z.1,z.2.1,z.2.2.1,z.2.2.2,0),rfl⟩
  original _ := rfl
  ordinary := W.paramOrd
  state _ := rfl
  ambient := Slots.empty D
  old _ := rfl
  widths _ h := h

variable {T : Slots D E} {U : Set (Space E.f → ℝ)} (h : SlotTower T U)

abbrev widen : Workspace B E := ⟨W.slots.append T,T.extended W.widths U,W.tower.append h,W.P⟩

def slotOrd : (W.widen h).Ord →L[ℝ] W.Ord :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.id ℝ _))

def slot : W.Prefix (W.widen h) where
  drop := T.first.prodMap (W.slotOrd h)
  onto z := by
    obtain ⟨x,hx⟩ := h.onto z.1
    exact ⟨(x,z.2.1,(z.2.2.1,0),z.2.2.2),Prod.ext hx rfl⟩
  original _ := rfl
  ordinary := W.slotOrd h
  state _ := rfl
  ambient := T
  old z := by
    let y := W.slots.split.symm (B.graph.state ((W.widen h).original z),z.2.2.1.1)
    exact Prod.ext rfl (congrArg Prod.fst (T.split.apply_symm_apply (y,z.2.2.1.2))).symm
  widths u hu := .inl ⟨u,hu,rfl⟩

end Hilbert16.Insertion.Workspace
