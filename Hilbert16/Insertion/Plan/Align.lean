module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Insertion.Plan.RowSplit
public import Hilbert16.Insertion.LiftInputs

@[expose] public section

/-! Restore the precise lower ordinary anchor before correcting the retained rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
variable (v σ)

def corrected (i : ℕ) : v.W.Inputs := ((input v i).1,A.rest.y (σ i),(input v i).2.2)
variable {v σ}
    (h : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
include h

theorem original_corrected : ∀ᶠ i in atTop,v.W.original (corrected v σ i) = A.rest.atHit (σ i) :=
  h.free.mono fun _ hi => Prod.ext hi rfl

theorem motion_corrected : Horizontal L (corrected v σ) (input v) := by
  refine ⟨.of_forall fun _ => rfl,h.symm.error.of_le (.of_forall fun i => ?_)⟩
  let x := input v i
  change ‖(x.1,A.rest.y (σ i),x.2.2) - (x.1,x.2.1,x.2.2)‖ ≤ ‖A.rest.atHit (σ i) - v.W.original x‖
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]
  exact le_max_right _ _

theorem physical_corrected (w : K.WidthRules) :
    L.Negligible (fun i => v.W.physical (corrected v σ i) - v.W.physical (input v i)) := by
  have hy := (v.W.goes v.c).comp (input_goes v)
  have hm := h.symm.move hy (w.tame C.H C.good)
  let j := (ContinuousLinearMap.inr ℝ (Insertion.X B.system.f) _).comp
    (v.W.slots.split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ v.W.slots.V))
  refine (hm.linear j).congr ?_
  filter_upwards [original_corrected h] with i hi
  let x := input v i
  change (0,v.W.slots.split.symm (C.H.state (A.rest.atHit (σ i)) - C.H.state (v.W.original x),0)) =
    (x.1,v.W.slots.split.symm (C.H.state (v.W.original (corrected v σ i)),x.2.2.1)) -
    (x.1,v.W.slots.split.symm (C.H.state (v.W.original x),x.2.2.1))
  rw [hi,Prod.mk_sub_mk,sub_self,← map_sub,Prod.mk_sub_mk,sub_self]

end Hilbert16.Insertion.Vertex.Centre
