module

public import Hilbert16.CauchyGreen.Compact
public import Hilbert16.CauchyGreen.Strip

@[expose] public section

/-! The distributional identity for the Cauchy transform of a bounded L¹ density. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

lemma kernel_prod_integrable {a g : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (hg : Integrable g) :
    Integrable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * a p.2 * g p.1) (volume.prod volume) := by
  let k := fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * a p.2 * g p.1
  have hm : AEStronglyMeasurable k (volume.prod volume) :=
    ((measurable_fst.sub measurable_snd).inv.aestronglyMeasurable.mul hi.1.comp_snd).mul hg.1.comp_fst
  apply (integrable_prod_iff hm).mpr
  refine ⟨.of_forall (fun x => (integrand_integrable hi hb x).mul_const (g x)), ?_⟩
  let C := B * (∫ v, nearKernel 1 v) + ∫ w, ‖a w‖
  refine (hg.norm.const_mul C).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with z
  have hk := ((nearKernel_integrable 1).comp_sub_left z).const_mul B
  have hl : (∫ w, ‖(z - w)⁻¹ * a w‖) ≤ C := by
    calc
      _ ≤ ∫ w, B * nearKernel 1 (z - w) + ‖a w‖ :=
        integral_mono (integrand_integrable hi hb z).norm (hk.add hi.norm)
          (integrand_bound hb z)
      _ = C := by rw [integral_add hk hi.norm, integral_const_mul, integral_sub_left_eq_self]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [show ∀ w, ‖k (z, w)‖ = ‖(z - w)⁻¹ * a w‖ * ‖g z‖ from fun w => norm_mul _ _]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

/-- Identity on compactly supported C¹ test functions, hence also on smooth tests. -/
theorem correction_weak_dbar {a f : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ z, correction a z * dbar f z) = -∫ z, a z * f z := by
  have hfi : Integrable (dbar f) :=
    (continuous_dbar hf).integrable_of_hasCompactSupport (compactSupport_dbar hc)
  have he (w : ℂ) : (∫ z, (z - w)⁻¹ * a w * dbar f z) = -((mass : ℂ) * (a w * f w)) := by
    have hs (z : ℂ) : (z - w)⁻¹ * a w * dbar f z = -a w * ((w - z)⁻¹ * dbar f z) := by
      rw [← neg_sub w z, inv_neg]
      ring
    simp_rw [hs, integral_const_mul]
    rw [show (∫ z, (w - z)⁻¹ * dbar f z) = mass • f w from compact_formula hf hc w, real_smul]
    ring
  have h : (∫ z, transform a z * dbar f z) = -((mass : ℂ) * ∫ w, a w * f w) := by
    simp_rw [transform, ← integral_mul_const]
    rw [integral_integral_swap (f := fun z w : ℂ => (z - w)⁻¹ * a w * dbar f z)
      (kernel_prod_integrable hi hb hfi)]
    simp_rw [he, integral_neg, integral_const_mul]
  simp_rw [correction_eq, mul_assoc, integral_const_mul, h]
  rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr mass_pos.ne'), one_mul]

end Hilbert16.CauchyGreen
