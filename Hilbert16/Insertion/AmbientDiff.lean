module

public import Hilbert16.Insertion.ThickCore

@[expose] public section

/-! Surjectivity of the independent projections makes their
directional differentiation identities global, even where a
source was extended by a nonsmooth function. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable (A : X →L[ℝ] Y) (hA : Surjective A)
include hA

theorem surj_differentiable {u : Y → ℝ} {z : X} (h : DifferentiableAt ℝ (u ∘ A) z) :
    DifferentiableAt ℝ u (A z) := by
  obtain ⟨M,hM⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let B := M.toContinuousLinearMap
  have hb (y) : A (B y) = y := DFunLike.congr_fun hM y
  let g := fun y => z + B (y - A z)
  have ht : g (A z) = z := by simp [g]
  have he : (u ∘ A) ∘ g = u := by
    funext y
    simp [g,hb]
  have ha : AnalyticAt ℝ g (A z) := analyticAt_const.add ((B.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hu : DifferentiableAt ℝ (u ∘ A) (g (A z)) := by rwa [ht]
  simpa only [he] using hu.comp _ ha.differentiableAt

theorem surj_diff (u : Y → ℝ) (v : X) :
    Scales.diff (u ∘ A) v = Scales.diff u (A v) ∘ A := by
  funext z
  unfold Scales.diff
  by_cases h : DifferentiableAt ℝ u (A z)
  · rw [fderiv_comp z h A.differentiableAt,A.fderiv]; rfl
  have hn : ¬ DifferentiableAt ℝ (u ∘ A) z := fun hc => h (surj_differentiable A hA hc)
  simp only [fderiv_zero_of_not_differentiableAt hn,comp_apply,fderiv_zero_of_not_differentiableAt h,zero_apply]

omit hA

theorem Addition.onto_first {α : Type} {f : Flags.Frame α} {g : Flags.Frame (α × ℝ)}
    (H : Addition f g) : Surjective H.first := by
  have hi : Injective H.oldX := fun i j he => Subtype.ext (lift.injective (congrArg Subtype.val he))
  intro u
  exact ⟨Function.extend H.oldX u 0,funext fun i => hi.extend_apply _ _ _⟩

theorem SlotTower.onto {α β : Type} {D : System α} {E : System β} {S : Slots D E} {U}
    (h : SlotTower S U) : Surjective S.first := by
  induction h with
  | empty => exact surjective_id
  | one P => exact P.T.add.onto_first
  | append _ _ ih ik => exact ih.comp ik

end Hilbert16.Insertion
