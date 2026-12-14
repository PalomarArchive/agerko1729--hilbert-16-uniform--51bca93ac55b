module

public import Hilbert16.CauchyGreen.Compact
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! A uniformly bounded continuous correction to holomorphy for Lemma 6.6(i). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

lemma exists_compact_localization {Ω : Set ℂ} {F : ℂ → ℂ} (ho : IsOpen Ω)
    (hF : ContDiffOn ℝ 1 F Ω) {z : ℂ} (hz : z ∈ Ω) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ f =ᶠ[𝓝 z] F := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun w => b w • F w, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.smul_right, ?_⟩
  · intro w
    by_cases hw : w ∈ closedBall z r
    · exact b.contDiff.contDiffAt.smul (hF.contDiffAt (ho.mem_nhds (hsub hw)))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv
    have hb : b v = 0 := b.zero_of_le_dist (le_of_not_ge hv)
    rw [hb, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with w hw
    simp [hw]

/-- Subtraction of the normalized transform recovers holomorphy locally by the compact
Cauchy–Pompeiu formula. The difference of the two densities vanishes near the point. -/
lemma corrected_differentiableOn {Ω : Set ℂ} {F a : ℂ → ℂ} {B : ℝ}
    (ho : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (ha : EqOn (dbar F) a Ω) :
    DifferentiableOn ℂ (fun w => F w - (mass : ℂ)⁻¹ * transform a w) Ω := by
  intro z hz
  obtain ⟨f, hf, hc, he⟩ := exists_compact_localization ho hF hz
  have hfi : Integrable (dbar f) :=
    (continuous_dbar hf).integrable_of_hasCompactSupport (compactSupport_dbar hc)
  obtain ⟨C, hC⟩ := (compactSupport_dbar hc).exists_bound_of_continuous (continuous_dbar hf)
  let d := fun w => dbar f w - a w
  have hd : ∀ w, ‖d w‖ ≤ C + B :=
    fun w => (norm_sub_le _ _).trans (add_le_add (hC w) (hb w))
  have hzero : ∀ᶠ w in 𝓝 z, d w = 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ), ho.mem_nhds hz] with w hw hm
    change dbar f w - a w = 0
    rw [← ha hm, dbar, dbar, hw, sub_self]
  have ht : DifferentiableAt ℂ (transform d) z :=
    transform_differentiableAt (hfi.sub hi) hd hzero
  apply DifferentiableAt.differentiableWithinAt
  apply (ht.const_mul (mass : ℂ)⁻¹).congr_of_eventuallyEq
  filter_upwards [he] with w hw
  rw [show transform d w = _ from transform_sub hfi hi hC hb w, mul_sub,
    compact_formula hf hc, real_smul, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr mass_pos.ne'), one_mul, hw]

/-- A single absolute constant controls the correction on the whole plane by the sup and
integral norms of the Wirtinger derivative on the open set. -/
theorem exists_correction :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Ω : Set ℂ) (F : ℂ → ℂ) (B : ℝ),
      IsOpen Ω → ContDiffOn ℝ 1 F Ω → IntegrableOn (dbar F) Ω →
      0 ≤ B → (∀ z ∈ Ω, ‖dbar F z‖ ≤ B) →
      ∃ T : ℂ → ℂ, Continuous T ∧
        (∀ z, ‖T z‖ ≤ c * (B + ∫ z in Ω, ‖dbar F z‖)) ∧
        DifferentiableOn ℂ (fun z => F z - T z) Ω := by
  let k := ∫ w, nearKernel 1 w
  have hk : 0 ≤ k := integral_nonneg (nearKernel_nonneg 1)
  refine ⟨‖(mass : ℂ)⁻¹‖ * (k + 1), by positivity, ?_⟩
  intro Ω F B ho hf hi hB hb
  let a := Ω.indicator (dbar F)
  have hai : Integrable a := hi.integrable_indicator ho.measurableSet
  have hab (w : ℂ) : ‖a w‖ ≤ B := by
    by_cases hw : w ∈ Ω
    · simpa [a, hw] using hb w hw
    · simpa [a, hw] using hB
  refine ⟨fun z => (mass : ℂ)⁻¹ * transform a z, continuous_const.mul (transform_continuous hai hab),
    ?_, corrected_differentiableOn ho hf hai hab (fun _ hw => (indicator_of_mem hw _).symm)⟩
  intro z
  have he : (∫ w, ‖a w‖) = ∫ w in Ω, ‖dbar F w‖ := by
    simp only [a, norm_indicator_eq_indicator_norm, integral_indicator ho.measurableSet]
  rw [norm_mul, mul_assoc, ← he]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (transform_bound hai hab z).trans ?_
  have hn : 0 ≤ ∫ w, ‖a w‖ := integral_nonneg fun _ => norm_nonneg _
  change B * k + _ ≤ _
  nlinarith [mul_nonneg hk hn]

end Hilbert16.CauchyGreen
