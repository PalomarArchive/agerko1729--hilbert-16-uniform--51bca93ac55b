module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! Integrability and holomorphy off the support for the Cauchy transform. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Metric MeasureTheory Filter Topology

def transform (a : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, (z - w)⁻¹ * a w

def nearKernel (r : ℝ) : ℂ → ℝ :=
  (closedBall 0 r).indicator fun v => ‖v‖⁻¹

lemma nearKernel_nonneg (r : ℝ) (v : ℂ) : 0 ≤ nearKernel r v :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) v

lemma nearKernel_integrable (r : ℝ) : Integrable (nearKernel r) := by
  have h : LocallyIntegrable (fun v : ℂ => ‖v‖⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [finrank_real_complex]) (by norm_num [finrank_real_complex])
    · filter_upwards with v
      simp [Real.rpow_neg_one]
    · exact measurable_norm.inv.aestronglyMeasurable
  exact (h.integrableOn_isCompact (isCompact_closedBall 0 r)).integrable_indicator
    measurableSet_closedBall

lemma integrand_bound {a : ℂ → ℂ} {B : ℝ} (ha : ∀ w, ‖a w‖ ≤ B) (z w : ℂ) :
    ‖(z - w)⁻¹ * a w‖ ≤ B * nearKernel 1 (z - w) + ‖a w‖ := by
  rw [norm_mul, norm_inv]
  by_cases h : z - w ∈ closedBall 0 1
  · rw [nearKernel, indicator_of_mem h]
    calc
      _ ≤ ‖z - w‖⁻¹ * B := mul_le_mul_of_nonneg_left (ha w) (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [nearKernel, indicator_of_notMem h, mul_zero, zero_add]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply inv_le_one_of_one_le₀
    exact le_of_not_ge (fun hh => h (mem_closedBall_zero_iff.mpr hh))

lemma integrand_integrable {a : ℂ → ℂ} {B : ℝ} (hi : Integrable a)
    (ha : ∀ w, ‖a w‖ ≤ B) (z : ℂ) : Integrable (fun w => (z - w)⁻¹ * a w) := by
  exact (((nearKernel_integrable 1).comp_sub_left z).const_mul B |>.add hi.norm).mono'
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hi.1)
    (Eventually.of_forall (integrand_bound ha z))

lemma transform_bound {a : ℂ → ℂ} {B : ℝ} (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) (z : ℂ) :
    ‖transform a z‖ ≤ B * (∫ w, nearKernel 1 w) + ∫ w, ‖a w‖ := by
  have h := ((nearKernel_integrable 1).comp_sub_left z).const_mul B
  calc
    _ ≤ ∫ w, B * nearKernel 1 (z - w) + ‖a w‖ :=
      norm_integral_le_of_norm_le (h.add hi.norm) (Eventually.of_forall (integrand_bound ha z))
    _ = _ := by rw [integral_add h hi.norm, integral_const_mul, integral_sub_left_eq_self]

lemma transform_sub {a b : ℂ → ℂ} {A B : ℝ} (hai : Integrable a) (hbi : Integrable b)
    (ha : ∀ w, ‖a w‖ ≤ A) (hb : ∀ w, ‖b w‖ ≤ B) (z : ℂ) :
    transform (fun w => a w - b w) z = transform a z - transform b z := by
  simp only [transform, mul_sub]
  exact integral_sub (integrand_integrable hai ha z) (integrand_integrable hbi hb z)

lemma transform_differentiableAt {a : ℂ → ℂ} {B : ℝ} {z : ℂ}
    (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) (hzero : ∀ᶠ w in 𝓝 z, a w = 0) :
    DifferentiableAt ℂ (transform a) z := by
  obtain ⟨r, hr, hz⟩ := Metric.mem_nhds_iff.mp hzero
  have hdist {x w : ℂ} (hx : x ∈ ball z (r / 2)) (hw : a w ≠ 0) :
      r / 2 ≤ ‖x - w‖ := by
    have h : r ≤ dist w z := le_of_not_gt fun h => hw (hz h)
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle w x z, mem_ball.mp hx]
  let k' := fun x w : ℂ => -((x - w) ^ 2)⁻¹ * a w
  have hm : AEStronglyMeasurable (k' z) :=
    (((measurable_const.sub measurable_id).pow_const 2).inv.neg).aestronglyMeasurable.mul hi.1
  have hb : ∀ w, ∀ x ∈ ball z (r / 2), ‖k' x w‖ ≤ ((r / 2) ^ 2)⁻¹ * ‖a w‖ := by
    intro w x hx
    by_cases hw : a w = 0
    · simp [k', hw]
    have hh := hdist hx hw
    simp only [k', norm_mul, norm_neg, norm_inv, norm_pow]
    gcongr
  have hd : ∀ w, ∀ x ∈ ball z (r / 2), HasDerivAt (fun v => (v - w)⁻¹ * a w) (k' x w) x := by
    intro w x hx
    by_cases hw : a w = 0
    · simpa [hw, k'] using hasDerivAt_const x (0 : ℂ)
    have hh : x - w ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le (hdist hx hw))
    simpa [k', div_eq_mul_inv] using (((hasDerivAt_id' x).sub_const w).inv hh).mul_const (a w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z (half_pos hr))
    (Eventually.of_forall fun v => (integrand_integrable hi ha v).1)
    (integrand_integrable hi ha z) hm (Eventually.of_forall hb)
    (hi.norm.const_mul _) (Eventually.of_forall hd)).2.differentiableAt

lemma integral_nearKernel {r : ℝ} (hr : 0 < r) :
    (∫ v, nearKernel r v) = r * ∫ v, nearKernel 1 v := by
  have he (v : ℂ) : nearKernel r v = r⁻¹ * nearKernel 1 (r⁻¹ • v) := by
    have hiff : r⁻¹ • v ∈ closedBall 0 1 ↔ v ∈ closedBall 0 r := by
      simp [abs_of_pos hr, inv_mul_le_iff₀ hr]
    by_cases h : v ∈ closedBall 0 r
    · rw [nearKernel, nearKernel, indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
      simp [abs_of_pos hr, mul_comm, hr.ne']
    · rw [nearKernel, nearKernel, indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h),
        mul_zero]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
    finrank_real_complex, smul_eq_mul]
  field_simp

lemma transform_near_bound {a : ℂ → ℂ} {B r : ℝ} {z : ℂ}
    (ha : ∀ w, ‖a w‖ ≤ B) (hr : 0 < r) (hs : ∀ w ∉ ball z r, a w = 0)
    {x : ℂ} (hx : x ∈ ball z r) :
    ‖transform a x‖ ≤ B * (2 * r * ∫ w, nearKernel 1 w) := by
  have hB := (norm_nonneg (a z)).trans (ha z)
  have hb (w : ℂ) : ‖(x - w)⁻¹ * a w‖ ≤ B * nearKernel (2 * r) (x - w) := by
    by_cases hw : w ∈ ball z r
    · have hm : x - w ∈ closedBall 0 (2 * r) := by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        linarith [mem_ball.mp hx, mem_ball.mp hw, dist_triangle x z w, dist_comm z w]
      rw [norm_mul, norm_inv, nearKernel, indicator_of_mem hm, mul_comm]
      exact mul_le_mul_of_nonneg_right (ha w) (by positivity)
    · rw [hs w hw, mul_zero, norm_zero]
      exact mul_nonneg hB (nearKernel_nonneg _ _)
  calc
    _ ≤ ∫ w, B * nearKernel (2 * r) (x - w) :=
      norm_integral_le_of_norm_le (((nearKernel_integrable _).comp_sub_left x).const_mul B)
        (Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self, integral_nearKernel (by positivity)]

/-- The part of the density near the point contributes uniformly little, and the remainder
has a holomorphic transform in a neighborhood of the point. -/
theorem transform_continuous {a : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) : Continuous (transform a) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hB := (norm_nonneg (a z)).trans (ha z)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ r : ℝ in 𝓝 0, B * (2 * r * ∫ w, nearKernel 1 w) < ε / 3 := by
    have hc : ContinuousAt (fun r : ℝ => B * (2 * r * ∫ w, nearKernel 1 w)) 0 := by fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using div_pos hε (by norm_num : (0 : ℝ) < 3))
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hsmall⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  let b := (ball z r).indicator a
  have hb : ∀ w, ‖b w‖ ≤ B := by
    intro w
    by_cases hw : w ∈ ball z r <;> simp [b, hw, ha w, hB]
  have hbi : Integrable b := hi.indicator measurableSet_ball
  have hnear (x : ℂ) (hx : x ∈ ball z r) : ‖transform b x‖ < ε / 3 :=
    (transform_near_bound hb hr (fun w hw => indicator_of_notMem hw _) hx).trans_lt hsmall
  let d := fun w => a w - b w
  have hd : ∀ w, ‖d w‖ ≤ B + B := fun w =>
    (norm_sub_le _ _).trans (add_le_add (ha w) (hb w))
  have hz : ∀ᶠ w in 𝓝 z, d w = 0 := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    simp [d, b, hw]
  have hf := (transform_differentiableAt (hi.sub hbi) hd hz).continuousAt
  filter_upwards [ball_mem_nhds z hr,
    Metric.tendsto_nhds.mp hf (ε / 3) (by positivity)] with x hx hdist
  have he (y : ℂ) : dist (transform a y) (transform d y) = ‖transform b y‖ := by
    rw [dist_eq_norm, show transform d y = _ from transform_sub hi hbi ha hb y]
    simp
  change dist (transform d x) (transform d z) < ε / 3 at hdist
  linarith [dist_triangle4 (transform a x) (transform d x) (transform d z) (transform a z),
    he x, he z, dist_comm (transform d z) (transform a z), hnear x hx,
    hnear z (mem_ball_self hr)]

end Hilbert16.CauchyGreen
