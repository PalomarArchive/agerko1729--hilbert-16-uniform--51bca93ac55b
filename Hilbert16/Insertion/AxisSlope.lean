module

public import Hilbert16.Insertion.LiftAxis
public import Hilbert16.Insertion.BoundedSlope

@[expose] public section

/-! First derivative of a perturbation in an affine ordinary direction. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} (A : B.Axis)

def turn : (B.X × A.E) × ℝ →L[ℝ] B.X × B.Y :=
  let x := ContinuousLinearMap.fst ℝ (B.X × A.E) ℝ
  let t := ContinuousLinearMap.snd ℝ (B.X × A.E) ℝ
  ((ContinuousLinearMap.fst ℝ _ _).comp x).prod
    (A.e.toContinuousLinearMap.comp (((ContinuousLinearMap.snd ℝ _ _).comp x).prod t))

theorem has_put (z) : HasFDerivAt A.put A.turn z := by
  refine (A.turn.hasFDerivAt.const_add (0,A.origin)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => Prod.ext (zero_add _).symm rfl

theorem first_jet {f : B.Scalar} {z} (h : DifferentiableAt ℝ f (A.put z)) :
    vertical (A.field f) 1 z = fderiv ℝ f (A.put z) (A.turn (0,1)) := by
  have ht := h.hasFDerivAt.comp z (A.has_put z)
  have he : DifferentiableAt ℝ (vertical (A.field f) 0) z := by rw [vertical_zero]; exact ht.differentiableAt
  rw [vertical_succ he,vertical_zero,field,ht.fderiv]
  rfl

theorem first_small {f : B.Scalar} (ha : ∀ᶠ z in B.ranges, DifferentiableAt ℝ f z)
    (ht : Tendsto (fderiv ℝ f) B.ranges (𝓝 0)) :
    Tendsto (vertical (A.field f) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
  let T := ContinuousLinearMap.apply ℝ ℝ (A.turn (0,1))
  have hh := (T.continuous.tendsto 0).comp (ht.comp A.put_limit)
  rw [map_zero] at hh
  exact hh.congr' ((A.put_limit.eventually ha).mono fun _ h => (A.first_jet h).symm)

end Hilbert16.Elimination.Box.Axis
