module

public import Hilbert16.Insertion.GraphControl

@[expose] public section

/-! Recovery of independent coordinates on an ordinary solution graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.ZeroGraph
open Elimination
variable {B : Box} {A : B.Axis} {F : B.Scalar} (C : A.Simple F)

def left (A : B.Axis) : B.X × B.Y →L[ℝ] B.X × A.E :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (A.e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))

theorem projects (z) : left A (embed C z) = left A (0,A.origin) + z := by
  refine Prod.ext (zero_add _).symm ?_
  change (A.e.symm (A.origin + A.e (z.2,_))).1 = (A.e.symm A.origin).1 + z.2
  rw [map_add,A.e.symm_apply_apply]
  rfl

theorem derivative {z} (hz : DifferentiableAt ℝ (embed C) z) :
    (left A).comp (fderiv ℝ (embed C) z) = ContinuousLinearMap.id ℝ (B.X × A.E) := by
  have he : (fun p => left A (0,A.origin) + p) =ᶠ[𝓝 z] left A ∘ embed C :=
    Eventually.of_forall fun _ => (projects C _).symm
  exact (((left A).hasFDerivAt.comp z hz.hasFDerivAt).congr_of_eventuallyEq he).unique
    ((hasFDerivAt_id z).const_add _)

theorem controls {ι : Type*} {l : Filter ι} {U : Floor l} {p : ι → B.X × A.E} (hp : Tendsto p l A.rest.ranges) :
    Controls U (fderiv ℝ (embed C) ∘ p) (fun _ => ContinuousLinearMap.id ℝ (B.X × A.E)) :=
  ((Controls.refl _).linear (left A)).congr .rfl
    ((hp.eventually (analytic C)).mono fun _ h => derivative C h.differentiableAt)

end Hilbert16.Insertion.ZeroGraph
