module

public import Hilbert16.Insertion.Slots

@[expose] public section

/-! The single-width projection through a previously solved centre. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion
variable {α : Type} {f : Frame α} {g : Frame (α × ℝ)}

def Addition.split (A : Addition f g) : Y g ≃L[ℝ] Y f × A.Extra :=
  ContinuousLinearEquiv.equivOfInverse (A.second.prod A.take) A.fill A.fill_take
    (fun _ => Prod.ext (A.project_fill _ _) (A.take_fill _ _))

namespace GraphLift
variable {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ} (P : GraphLift G w)

theorem drifts : Tendsto P.T.add.first P.E.box.drift D.box.drift := by
  have hx : Tendsto (P.T.add.first ∘ P.E.box.x) atTop D.box.free :=
    ((G.inputs.comp B.hx).comp P.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => (congrArg Prod.fst (P.anchor i)).symm)
  have hu : D.box.free ≤ D.box.drift := D.box.thick.hx
  obtain ⟨σ,hs,hh⟩ := D.box.near_indices (hx.mono_right hu)
  exact D.box.drift_map _ _ hs hh

def slots : Slots D P.E where
  V := P.T.add.Extra
  first := P.T.add.first
  split := P.T.add.split
  drifts := P.drifts
  nodes i := by
    refine ⟨P.T.index i,fun z => ?_⟩
    have h := congrFun (P.T.exact_node i) z
    rw [P.R.exact_node] at h
    exact h

theorem old_slots (z) : P.slots.old z = P.T.old z := rfl

end GraphLift
end Hilbert16.Insertion
