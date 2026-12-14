module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Hilbert16.Dbar
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! Smooth approximations to the Cauchy kernel and their Wirtinger derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

def den (r : ℝ) (z : ℂ) : ℂ := z * conjCLE z + (r : ℂ) ^ 2

lemma den_eq (r : ℝ) (z : ℂ) : den r z = ↑(r ^ 2 + ‖z‖ ^ 2) := by
  simp [den, mul_conj', add_comm]

lemma den_ne_zero {r : ℝ} (hr : 0 < r) (z : ℂ) : den r z ≠ 0 := by
  rw [den_eq, ofReal_ne_zero]
  positivity

lemma den_contDiff (r : ℝ) : ContDiff ℝ 1 (den r) :=
  (contDiff_id.mul conjCLE.contDiff).add contDiff_const

def kernel (r : ℝ) (z : ℂ) : ℂ := conjCLE z * (den r z)⁻¹

lemma kernel_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (kernel r) :=
  conjCLE.contDiff.mul ((den_contDiff r).inv (den_ne_zero hr))

lemma dbar_conj (z : ℂ) : dbar conjCLE z = 1 := by
  rw [dbar, conjCLE.hasFDerivAt.fderiv]
  change (conjCLE 1 + I * conjCLE I) / 2 = 1
  simp [I_mul_I]

lemma dbar_den (r : ℝ) (z : ℂ) : dbar (den r) z = z := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) z).mul conjCLE.hasFDerivAt).add_const
    ((r : ℂ) ^ 2)).fderiv
  change fderiv ℝ (den r) z = _ at hd
  rw [dbar, hd]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
  change (z * conjCLE 1 + conjCLE z * 1 + I * (z * conjCLE I + conjCLE z * I)) / 2 = z
  simp only [conjCLE_apply, map_one, conj_I]
  linear_combination ((starRingEnd ℂ z - z) / 2) * I_mul_I

def approx (r : ℝ) (z : ℂ) : ℝ := r ^ 2 / (r ^ 2 + ‖z‖ ^ 2) ^ 2

lemma dbar_kernel {r : ℝ} (hr : 0 < r) (z : ℂ) : dbar (kernel r) z = approx r z := by
  have he : (fun v => den r v * kernel r v) = conjCLE := by
    funext v
    rw [kernel, mul_left_comm, mul_inv_cancel₀ (den_ne_zero hr v), mul_one]
  have hd := dbar_mul ((den_contDiff r).differentiable one_ne_zero z)
    ((kernel_contDiff hr).differentiable one_ne_zero z)
  rw [he, dbar_conj, dbar_den] at hd
  rw [approx, ofReal_div, ofReal_pow, ofReal_pow, ← den_eq]
  unfold kernel at hd
  change 1 = den r z * dbar (kernel r) z + (conjCLE z * (den r z)⁻¹) * z at hd
  field_simp [den_ne_zero hr] at hd ⊢
  unfold den at hd ⊢
  linear_combination -hd

lemma dbar_reflect {f : ℂ → ℂ} {z w : ℂ} (h : DifferentiableAt ℝ f (z - w)) :
    dbar (fun v => f (z - v)) w = -dbar f (z - w) := by
  have hd := (h.hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub z)).fderiv
  change fderiv ℝ (fun v => f (z - v)) w = _ at hd
  simp only [dbar, hd, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg]
  ring

lemma kernel_bound {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖kernel r z‖ ≤ ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · simp [hz, kernel]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [kernel, norm_mul, conjCLE_apply, norm_conj, norm_inv, norm_inv, den_eq,
    norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  nlinarith [sq_nonneg r]

lemma kernel_tendsto (z : ℂ) : Tendsto (fun r => kernel r z) (𝓝 0) (𝓝 z⁻¹) := by
  by_cases hz : z = 0
  · simp [hz, kernel]
  have hn : den 0 z ≠ 0 := by simp [den_eq, hz]
  have he : kernel 0 z = z⁻¹ := by
    rw [inv_def z]
    simp [kernel, den_eq, normSq_eq_norm_sq]
  rw [← he]
  change ContinuousAt (fun r => kernel r z) 0
  have hd : ContinuousAt (fun r => den r z) 0 := by unfold den; fun_prop
  exact continuousAt_const.mul (hd.inv₀ hn)

lemma approx_integrable : Integrable (approx 1) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4)
    (by norm_num [finrank_real_complex])
  convert h using 1
  ext z
  rw [show -(4 : ℝ) / 2 = -2 by norm_num, Real.rpow_neg (by positivity)]
  simp [approx]

lemma approx_continuous {r : ℝ} (hr : 0 < r) : Continuous (approx r) := by
  unfold approx
  exact continuous_const.div (by fun_prop) (fun z => by positivity)

def mass : ℝ := ∫ z, approx 1 z

lemma mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℂ))
    (approx_continuous zero_lt_one) approx_integrable
  · intro z
    change 0 ≤ approx 1 z
    unfold approx
    positivity
  · simp [approx]

end Hilbert16.CauchyGreen
