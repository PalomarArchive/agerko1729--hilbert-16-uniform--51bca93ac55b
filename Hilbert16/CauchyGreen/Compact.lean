module

public import Hilbert16.CauchyGreen.Kernel
public import Hilbert16.CauchyGreen.Transform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! The Cauchy–Pompeiu formula on the plane for compactly supported functions. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

lemma continuous_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) :=
  continuousOn_univ.mp (continuousOn_dbar isOpen_univ hf.contDiffOn)

lemma compactSupport_dbar {f : ℂ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (dbar f) :=
  (hc.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℂ => (A 1 + I * A I) / 2) (by simp)

lemma integral_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ w, dbar f w) = 0 := by
  have hi (v : ℂ) : Integrable (fun w => fderiv ℝ f w v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : ℂ) : (∫ w, fderiv ℝ f w v) = 0 := by
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : ℂ => (1 : ℂ)) (g := f) (μ := volume) (v := v) (by simp)
      (by simpa using hi v) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
    simpa using he
  simp only [dbar, integral_div, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul,
    hz, mul_zero, add_zero, zero_div]

lemma integral_kernel_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (∫ w, kernel r (z - w) * dbar f w) = ∫ w, approx r (z - w) • f w := by
  let k := fun w => kernel r (z - w)
  have hk : ContDiff ℝ 1 k := (kernel_contDiff hr).comp (contDiff_const.sub contDiff_id)
  have hd (w : ℂ) : dbar (fun v => k v * f v) w =
      k w * dbar f w - approx r (z - w) • f w := by
    rw [dbar_mul (hk.differentiable one_ne_zero w) (hf.differentiable one_ne_zero w)]
    rw [show dbar k w = -dbar (kernel r) (z - w) from
      dbar_reflect ((kernel_contDiff hr).differentiable one_ne_zero _),
      dbar_kernel hr, real_smul]
    ring
  have h₁ : Integrable (fun w => k w * dbar f w) :=
    (hk.continuous.mul (continuous_dbar hf)).integrable_of_hasCompactSupport
      (compactSupport_dbar hc).mul_left
  have h₂ : Integrable (fun w => approx r (z - w) • f w) :=
    (((approx_continuous hr).comp (continuous_const.sub continuous_id)).smul
      hf.continuous).integrable_of_hasCompactSupport hc.smul_left
  have he := integral_dbar (hk.mul hf) hc.mul_left
  change (∫ w, dbar (fun v => k v * f v) w) = 0 at he
  simp_rw [hd] at he
  rw [integral_sub h₁ h₂] at he
  exact sub_eq_zero.mp he

lemma integral_approx_scale (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (∫ w, approx r (z - w) • f w) = ∫ v, approx 1 v • f (z - r • v) := by
  have ha (v : ℂ) : approx r (r • v) = (r ^ 2)⁻¹ * approx 1 v := by
    rw [approx, approx, norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  let g := fun v => approx r v • f (z - v)
  have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  rw [finrank_real_complex] at h
  change (∫ v, approx r (r • v) • f (z - r • v)) = (r ^ 2)⁻¹ • ∫ v, g v at h
  simp_rw [ha, mul_smul] at h
  rw [integral_smul] at h
  have he : (∫ v, g v) = ∫ v, approx 1 v • f (z - r • v) := by
    exact smul_right_injective ℂ (show (r ^ 2)⁻¹ ≠ 0 by positivity) h.symm
  rw [← he, ← integral_sub_left_eq_self g volume z]
  simp [g]

/-- The positive constant is the total mass of the approximate identity. -/
theorem compact_formula {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (z : ℂ) : transform (dbar f) z = mass • f z := by
  have hd := continuous_dbar hf
  have hi : Integrable (dbar f) := hd.integrable_of_hasCompactSupport (compactSupport_dbar hc)
  obtain ⟨B, hB⟩ := (compactSupport_dbar hc).exists_bound_of_continuous hd
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h₁ : Tendsto (fun r => ∫ w, kernel r (z - w) * dbar f w)
      (𝓝[>] (0 : ℝ)) (𝓝 (transform (dbar f) z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖(z - w)⁻¹ * dbar f w‖)
    · filter_upwards [hp] with r hr
      exact (((kernel_contDiff hr).continuous.comp (continuous_const.sub continuous_id)).mul
        hd).aestronglyMeasurable
    · filter_upwards [hp] with r hr
      filter_upwards with w
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (kernel_bound hr _) (norm_nonneg _)
    · exact (integrand_integrable hi hB z).norm
    · filter_upwards with w
      exact ((kernel_tendsto (z - w)).mono_left nhdsWithin_le_nhds).mul_const _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have h₂ : Tendsto (fun r : ℝ => ∫ v, approx 1 v • f (z - r • v))
      (𝓝[>] 0) (𝓝 (mass • f z)) := by
    rw [mass, ← integral_smul_const]
    apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖approx 1 v‖ * C)
    · filter_upwards with r
      have he : Continuous (fun v : ℂ => z - r • v) := by fun_prop
      exact ((approx_continuous zero_lt_one).smul (hf.continuous.comp he)).aestronglyMeasurable
    · filter_upwards with r
      filter_upwards with v
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact approx_integrable.norm.mul_const _
    · filter_upwards with v
      have h : Continuous (fun r : ℝ => approx 1 v • f (z - r • v)) := by
        have := hf.continuous
        fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_nhds_unique h₁
  refine h₂.congr' ?_
  filter_upwards [hp] with r hr
  rw [integral_kernel_dbar hf hc hr, integral_approx_scale f hr]

end Hilbert16.CauchyGreen
