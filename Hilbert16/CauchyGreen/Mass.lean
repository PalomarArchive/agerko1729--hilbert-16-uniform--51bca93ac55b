module

public import Hilbert16.CauchyGreen.Kernel
public import Hilbert16.CauchyGreen.Transform
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Normalization of the Cauchy integral with respect to planar Lebesgue measure. -/

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

lemma radial (g : ℝ → ℝ) :
    (∫ z : ℂ, g ‖z‖) = 2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * g x := by
  rw [integral_fun_norm_addHaar volume g, finrank_real_complex]
  simp [Measure.real, Complex.volume_ball, nsmul_eq_mul, mul_assoc]

lemma nearKernel_integral_one : (∫ z, nearKernel 1 z) = 2 * Real.pi := by
  let g := (Iic (1 : ℝ)).indicator (fun x => x⁻¹)
  have he (z : ℂ) : nearKernel 1 z = g ‖z‖ := by
    classical
    simp [nearKernel, g, indicator_apply]
  simp_rw [he, radial g]
  have h : (∫ x in Ioi (0 : ℝ), x * g x) = ∫ x in Ioi (0 : ℝ), (Iic 1).indicator (fun _ => (1 : ℝ)) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hn : x ≠ 0 := ne_of_gt hx
    by_cases hy : x ∈ Iic (1 : ℝ) <;> simp [g, hy, hn]
  rw [h, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, setIntegral_const]
  simp

theorem mass_eq_pi : mass = Real.pi := by
  let g := fun x : ℝ => 1 / (1 + x ^ 2) ^ 2
  let f := fun x : ℝ => -(1 + x ^ 2)⁻¹ / 2
  have he (z : ℂ) : approx 1 z = g ‖z‖ := by simp [approx, g]
  have hd (x : ℝ) : HasDerivAt f (x * g x) x := by
    have hn : 1 + x ^ 2 ≠ 0 := by positivity
    have h := (((((hasDerivAt_id' x).pow 2).const_add 1).inv hn).neg).div_const 2
    convert h using 1
    simp [g]
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa [f] using (tendsto_inv_atTop_zero.comp h).neg.div_const 2
  have hi : (∫ x in Ioi (0 : ℝ), x * g x) = 0 - f 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
      (fun x hx => mul_nonneg (le_of_lt hx) (by unfold g; positivity)) ht
  unfold mass
  simp_rw [he, radial g, hi]
  norm_num [f]
  ring

end Hilbert16.CauchyGreen
