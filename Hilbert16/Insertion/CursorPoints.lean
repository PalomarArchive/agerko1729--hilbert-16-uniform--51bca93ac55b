module

public import Hilbert16.Insertion.CursorAxis

@[expose] public section

/-! Reference points project exactly along each solved direction.
Closeness in powers of the floor survives the affine projection. -/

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

variable (x : ℕ → X D.f × T) (ξ : ℕ → Y.points) (t : X D.f × T → ℝ)

def below (i : ℕ) : (Q.axis A).rest.X × (Q.axis A).rest.Y := (Q.first.symm (ξ i).1,(x i).2,M.extra (ξ i))

theorem read_below (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1) :
    Q.part A ∘ Q.below A x ξ =ᶠ[atTop] x :=
  he.mono fun _ hi => Prod.ext ((congrArg M.free (Q.first.apply_symm_apply _)).trans hi) rfl

theorem shadow_plan (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1) :
    (Q.axis A).plan (t ∘ Q.part A) ∘ Q.below A x ξ =ᶠ[atTop] Q.shadow (A.plan t ∘ x) ξ := by
  filter_upwards [Q.read_below A x ξ he] with i hi
  refine Prod.ext rfl ?_
  apply Q.ordinary.injective
  rw [comp_apply,Q.ordinary_plan,shadow,Q.ordinary.apply_symm_apply]
  exact Prod.ext (congrArg (fun z => A.read ((x i).2,t z)) hi) rfl

def heightMap : Q.Z.points →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (Q.axis A).e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ _ _)

theorem height_plan (s : (Q.axis A).rest.Scalar) (z) : Q.heightMap A ((Q.axis A).plan s z - Q.centre A) = s z := by
  let R := Q.axis A
  change (R.e.symm (R.origin + R.e (z.2,s z) - R.origin)).2 = _
  rw [add_sub_cancel_left,R.e.symm_apply_apply]

variable {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) {a : ℝ}
  (he : ∀ᶠ i in atTop, M.free (ξ i).1 = (x i).1)
  (hc : Implicit.Rate atTop U a (fun i => Q.shadow (A.plan t ∘ x) ξ i - Q.Z.box.atHit i))
  (s : (Q.axis A).rest.Scalar) (hs : (Q.axis A).plan s ∘ (Q.axis A).rest.atHit =ᶠ[atTop] Q.Z.box.atHit)
include hu he hc hs

theorem shadows_close : Implicit.Rate atTop U a (fun i => Q.below A x ξ i - (Q.axis A).rest.atHit i) := by
  refine (hc.linear hu (Q.forget A)).congr ?_
  filter_upwards [Q.shadow_plan A x ξ t he,hs] with i ht hs
  rw [← ht,← hs,← sub_sub_sub_cancel_right _ _ (Q.centre A),map_sub,comp_apply,comp_apply,Q.forget_plan,Q.forget_plan]

theorem heights_close : Implicit.Rate atTop U a (fun i => (t ∘ Q.part A) (Q.below A x ξ i) - s ((Q.axis A).rest.atHit i)) := by
  refine (hc.linear hu (Q.heightMap A)).congr ?_
  filter_upwards [Q.shadow_plan A x ξ t he,hs] with i ht hs
  rw [← ht,← hs,← sub_sub_sub_cancel_right _ _ (Q.centre A),map_sub,comp_apply,comp_apply,Q.height_plan,Q.height_plan]

end Workspace.Setup.Cursor

end Hilbert16.Insertion
