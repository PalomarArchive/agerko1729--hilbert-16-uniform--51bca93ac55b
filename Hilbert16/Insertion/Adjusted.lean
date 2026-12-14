module

public import Hilbert16.Insertion.First.Rates
public import Hilbert16.Insertion.UpperReplica
public import Hilbert16.Insertion.StackRun
public import Hilbert16.Insertion.RebuiltUnit

@[expose] public section

/-! The independent inputs after the first solve. These conditions
allow both exact and controlled simultaneous equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}

structure Adjusted (h : Tendsto p atTop (W.ranges c)) (T : C.Raised h) (M : W.Setup Y)
    (N : HitFloor) (y : Y.points → (C.upper W).Inputs) (z : ℕ → W.Inputs) (b : ℝ) : Prop where
  onto : Surjective M.free
  split : ∀ v, ((C.raisedAxis h).unpack (y v)).1 = M.project v
  arrives : Tendsto y Y.box.ranges ((C.upper W).ranges c)
  presence : AffineCore Y.box.ranges y
  joint : ∀ a, JointFactor Y.chart ((C.upper W).factor a ∘ y)
  bounds : ∃ v, ∀ᶠ i in atTop, |pivot T (y (Y.box.atHit i))| ≤ v * N.r i
  rates : JetTest.Rates atTop (clock N) Y.box.atHit 1 (pivot T ∘ y)
  old : Tendsto z atTop (W.ranges c)
  fixed : ∀ᶠ i in atTop, W.project (z i).1 = W.project (M.project (Y.box.atHit i)).1
  shift : Implicit.Rate atTop (clock N) b (fun i => z i - M.project (Y.box.atHit i))
  small : ∃ v, ∀ᶠ i in atTop, ‖(C.upper W).physical (y (Y.box.atHit i)) - W.physical (z i)‖ ≤ v * N.r i

namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
include j

theorem at_ranges : Tendsto y Y.box.ranges (C.raisedBox h).ranges := by
  rw [C.raised_ranges]; exact j.arrives

theorem lower_goes : Tendsto M.project Y.box.ranges (W.ranges c) := by
  rw [← C.rest_ranges h]
  exact (tendsto_fst.comp ((C.raisedAxis h).unpack_limit.comp j.at_ranges)).congr' (.of_forall j.split)

theorem lift : ∃ ξ : ℕ → Y.points, M.project ∘ ξ = z ∧
    Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i) := by
  have hf : Surjective M.project := by
    intro v
    obtain ⟨u,hf⟩ := j.onto v.1
    exact ⟨(u,M.ordinary.symm (v.2,0)),Prod.ext hf (congrArg Prod.fst (M.ordinary.apply_symm_apply _))⟩
  obtain ⟨e,he⟩ := M.project.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let J := e.toContinuousLinearMap
  have hJ (v) : M.project (J v) = v := DFunLike.congr_fun he v
  refine ⟨fun i => Y.box.atHit i + J (z i - M.project (Y.box.atHit i)),?_,?_⟩
  · funext i; simp only [comp_apply,map_add,hJ,add_sub_cancel]
  exact (j.shift.linear (time N) J).congr (.of_forall fun _ => (add_sub_cancel_left _ _).symm)

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
