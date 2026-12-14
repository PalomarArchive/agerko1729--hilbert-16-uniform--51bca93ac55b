module

public import Hilbert16.Insertion.Stretch
public import Hilbert16.Reexpansion.Newton

@[expose] public section

/-! Square a controlled map before calibrating the input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Controls
open Elimination Reexpansion
variable {ι : Type*} {l : Filter ι} {L : Floor l}
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : ι → X →L[ℝ] X}

theorem unit (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ X)) : ∀ᶠ i in l, IsUnit (A i) := by
  filter_upwards [h.injective] with i hi
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := (A i).toLinearMap)).mp hi⟩

theorem loss (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ X)) : L.Moderate (Ring.inverse ∘ A) :=
  h.inverse (h.unit.mono fun i hi v => DFunLike.congr_fun (Ring.mul_inverse_cancel (A i) hi) v)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem newton_square (J : Y ≃L[ℝ] X) {f : X → Y} {x : ι → X}
    (h : Controls L (fderiv ℝ f ∘ x) (fun _ => ContinuousLinearMap.id ℝ X))
    (ha : ∀ᶠ i in l, DifferentiableAt ℝ f (x i)) :
    Controls L (fderiv ℝ (J ∘ f) ∘ x) (fun _ => ContinuousLinearMap.id ℝ X) := by
  let A := fderiv ℝ (J ∘ f) ∘ x
  have he : (fun i => J.symm.toContinuousLinearMap.comp (A i)) =ᶠ[l] fderiv ℝ f ∘ x := by
    filter_upwards [ha] with i hi
    dsimp only [A,comp_apply]
    rw [(J.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v => J.symm_apply_apply _
  exact (((refl A).linear J.symm.toContinuousLinearMap).congr .rfl he).trans h

theorem reference {x : ι → X} {f : ι → X → X} {a : ℕ}
    (h : Controls L (fun i => fderiv ℝ (f i) (x i)) (fun _ => ContinuousLinearMap.id ℝ X))
    (hs : ∀ᶠ q in over l (balls L x a), ContDiffAt ℝ 2 (f q.1) q.2)
    (h₂ : (overFloor L (balls L x a)).Moderate (fun q => iteratedFDeriv ℝ 2 (f q.1) q.2)) :
    Reexpansion.Reference L x a f :=
  ⟨h.unit,h.loss,hs,h₂⟩

end Hilbert16.Insertion.Controls
