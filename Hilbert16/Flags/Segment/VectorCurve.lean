module

public import Hilbert16.Flags.Segment.ReadCurve

@[expose] public section

/-! Operator norm and defect bounds on an arc from its
individual coordinates. -/

noncomputable section
open Function Complex Set Filter Topology
namespace Hilbert16.CauchyGreen
variable {E I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {g : ℂ → E} {z : ℂ}
open ContinuousLinearMap

lemma speed_projection (hf : DifferentiableAt ℝ g z) (P : E →L[ℂ] ℂ) (u : ℂ) :
    P (fderiv ℝ g z u) = fderiv ℝ (P ∘ g) z u :=
  (congrArg (fun D : ℂ →L[ℝ] ℂ => D u)
    (((P.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt).fderiv)).symm

lemma defect_projection (hf : DifferentiableAt ℝ g z) (P : E →L[ℂ] ℂ) :
    P (wirtinger g z) = dbar (P ∘ g) z := by
  rw [←wirtinger_scalar,wirtinger_chain hf P.differentiableAt,(P.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable {f : ℂ → (I → ℂ) × (J → ℂ)} {C : ℝ}
local notation "fstP" => ContinuousLinearMap.fst ℂ (I → ℂ) (J → ℂ)
local notation "sndP" => ContinuousLinearMap.snd ℂ (I → ℂ) (J → ℂ)

lemma speed_vector (hf : DifferentiableAt ℝ f z) (hC : 0 ≤ C)
    (ha : ∀ i,‖fderiv ℝ (fun w => (f w).1 i) z‖ ≤ C)
    (hb : ∀ j,‖fderiv ℝ (fun w => (f w).2 j) z‖ ≤ C) : ‖fderiv ℝ f z‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => ?_
  have ht (P : ((I → ℂ) × (J → ℂ)) →L[ℂ] ℂ) (h : ‖fderiv ℝ (P ∘ f) z‖ ≤ C) :
      ‖P (fderiv ℝ f z u)‖ ≤ C := by
    rw [speed_projection hf]
    exact ((fderiv ℝ (P ∘ f) z).le_opNorm u).trans (by rwa [hu,mul_one])
  exact max_le ((pi_norm_le_iff_of_nonneg hC).mpr fun i => ht ((proj i).comp fstP) (ha i))
    ((pi_norm_le_iff_of_nonneg hC).mpr fun j => ht ((proj j).comp sndP) (hb j))

lemma defect_vector (hf : DifferentiableAt ℝ f z)
    (ha : ∀ i,DifferentiableAt ℂ (fun w => (f w).1 i) z) :
    ‖wirtinger f z‖ ≤ ∑ j,‖dbar (fun w => (f w).2 j) z‖ := by
  let C := ∑ j,‖dbar (fun w => (f w).2 j) z‖
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine max_le ((pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg hc).mpr fun j => ?_)
  · have he := defect_projection hf ((proj i).comp fstP)
    change (wirtinger f z).1 i = dbar (fun w => (f w).1 i) z at he
    rw [he,dbar_eq_zero (ha i),norm_zero]
    exact hc
  have he := defect_projection hf ((proj j).comp sndP)
  change (wirtinger f z).2 j = dbar (fun w => (f w).2 j) z at he
  rw [he]
  exact Finset.single_le_sum (f := fun j => ‖dbar (fun w => (f w).2 j) z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

end Hilbert16.CauchyGreen
