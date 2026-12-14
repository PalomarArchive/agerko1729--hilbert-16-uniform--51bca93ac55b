module

public import Hilbert16.Insertion.Cursor

@[expose] public section

/-! Change to the indicated coordinate axis without moving the
extra inputs of the active chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

namespace Workspace.Setup.Cursor
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
    {M : W.Setup Y} (Q : M.Cursor V) (A : Split V T)

abbrev axis : Q.Z.box.Axis :=
  ⟨T × M.Extra,(A.extend M.Extra).e.trans Q.ordinary.symm,Q.ordinary.symm (A.origin,0)⟩

def part : (Q.axis A).rest.X × (Q.axis A).rest.Y →L[ℝ] X D.f × T :=
  (M.free.comp Q.first.toContinuousLinearMap).prodMap (ContinuousLinearMap.fst ℝ _ _)

def forget : Q.Z.points →L[ℝ] (Q.axis A).rest.X × (Q.axis A).rest.Y :=
  (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.fst ℝ _ _).comp (Q.axis A).e.symm.toContinuousLinearMap)

def centre : Q.Z.points := (0,(Q.axis A).origin)

theorem forget_plan (s : (Q.axis A).rest.Scalar) (z) :
    Q.forget A ((Q.axis A).plan s z - Q.centre A) = z := by
  refine Prod.ext (sub_zero _) ?_
  let R := Q.axis A
  change (R.e.symm (R.origin + R.e (z.2,s z) - R.origin)).1 = _
  rw [add_sub_cancel_left,R.e.symm_apply_apply]

theorem ordinary_plan (s : (Q.axis A).rest.Scalar) (z) :
    Q.ordinary ((Q.axis A).plan s z).2 = (A.read (z.2.1,s z),z.2.2) := by
  change Q.ordinary (Q.ordinary.symm (A.origin,0) + Q.ordinary.symm ((A.extend M.Extra).e (z.2,s z))) = _
  rw [← map_add,Q.ordinary.apply_symm_apply]
  exact A.extend_read _ _ _

theorem commute (s : X D.f × T → ℝ) : Q.param ∘ (Q.axis A).plan (s ∘ Q.part A) = A.plan s ∘ Q.part A :=
  funext fun z => Prod.ext rfl (congrArg Prod.fst (Q.ordinary_plan A (s ∘ Q.part A) z))

theorem turn : Q.param (0,(Q.axis A).dir) = (0,A.dir) :=
  Prod.ext (map_zero (M.free.comp Q.first.toContinuousLinearMap))
    (congrArg Prod.fst (Q.ordinary.apply_symm_apply ((A.extend M.Extra).dir)))

variable (s : (Q.axis A).rest.Scalar) {H : StateGraph Q.Z.system (Q.axis A).rest} (hh : K.good H)

abbrev next : M.Cursor T where
  Z := Vertex.of hh
  first := Q.first
  ordinary := .refl ℝ _
  forward := Q.forward ∘ (Q.axis A).plan s
  linear z := Q.linear _
  extra z := (Q.extra _).trans (congrArg Prod.snd (Q.ordinary_plan A s z))
  recover := (Q.forget A).comp Q.recover
  offset := Q.forget A (Q.offset - Q.centre A)
  identity z := by
    change Q.forget A (Q.recover (Q.forward ((Q.axis A).plan s z))) + _ = _
    rw [← map_add,← add_sub_assoc,Q.identity,Q.forget_plan]

theorem ref_next (p : X D.f × V → W.Ord) (t : X D.f × T → ℝ) :
    (Q.next A s hh).ref (p ∘ A.plan t) = Q.ref p ∘ (Q.axis A).plan (t ∘ Q.part A) := by
  funext z
  refine Prod.ext rfl (congrArg M.ordinary.symm (Prod.ext ?_ ?_))
  · exact congrArg p (congrFun (Q.commute A t) z).symm
  exact congrArg (fun r : V × M.Extra => r.2) (Q.ordinary_plan A (t ∘ Q.part A) z).symm

end Workspace.Setup.Cursor

end Hilbert16.Insertion
