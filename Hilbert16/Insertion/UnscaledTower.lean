module

public import Hilbert16.Insertion.Unscaled

@[expose] public section

/-! Lift a derivative at the centre by differentiation holding
the derivative-pivot value constant. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
    {S : Set B.Scalar} (hp : Unscaled B.ranges S (pivot C)) (hS : ∀ f ∈ S, Core B.ranges f)

namespace Unscaled
include hp hS

theorem inv_jacobian : Unscaled B.ranges S (Insertion.jacobian C)⁻¹ := by
  obtain ⟨u,hu,ht⟩ := (A.root_contact C).derivative_limit (hp.core hS).analytic
  exact (hp.diff _).inv hu (ht.mono_left B.ranges_le_nearby)

theorem tower {f} (hf : Unscaled B.ranges S f) (j : ℕ) : Unscaled B.ranges S (iterate C f j) := by
  induction j with
  | zero => exact hf
  | succ n ih =>
    rw [iterate,div_eq_mul_inv]
    exact (ih.diff _).mul (inv_jacobian C hp hS)

theorem computed {f} (hf : Unscaled B.ranges S f) (n : ℕ) : Unscaled B.ranges S (rebuild C f n) := by
  let R := ring B.ranges S
  let a := fun j : ℕ => (-pivot C)^j * (fun _ => (j.factorial:ℝ)⁻¹) * iterate C f j
  have hj (j : ℕ) : a j ∈ R := R.mul_mem (R.mul_mem (R.pow_mem hp.neg j) (constant _)) (tower C hp hS hf j)
  have he : rebuild C f n = ∑ j ∈ Finset.range n, a j := by
    funext z
    simp only [rebuild,Finset.sum_apply,a,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,div_eq_mul_inv]
  rw [he]; exact R.sum_mem fun j _ => hj j

theorem horizontal {f} (hf : Unscaled B.ranges S f) (v : A.rest.X × A.rest.Y) :
    ∃ g, Unscaled B.ranges S g ∧
      Scales.diff (f ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] g ∘ StateGraph.embed C := by
  let g := Scales.diff f (A.flat v) - Scales.diff (pivot C) (A.flat v) * iterate C f 1
  refine ⟨g,(ring B.ranges S).sub_mem (hf.diff _) ((hp.diff _).mul (tower C hp hS hf 1)),?_⟩
  have ht := A.root_contact C
  have ha := (hp.core hS).analytic
  have hb := eventually_bind.mpr ((hf.core hS).analytic.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [ht.derivative ha v,ht.near_analytic,ht.nearby.eventually hb] with z he hx hz
  have hv := Axis.diff_plan hx.differentiableAt hz.differentiableAt v
  rw [he] at hv
  change Scales.diff (f ∘ A.plan C.base) v z =
    Scales.diff f (A.flat v) (A.plan C.base z) - Scales.diff (pivot C) (A.flat v) (A.plan C.base z) *
      (Scales.diff f (0,A.dir) (A.plan C.base z) / Scales.diff (pivot C) (0,A.dir) (A.plan C.base z))
  rw [hv]; dsimp only [pivot,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]; ring

end Unscaled
end Hilbert16.Insertion
