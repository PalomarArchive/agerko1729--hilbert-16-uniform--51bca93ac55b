module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! An L¹ majorant on the semi-infinite strip of Hypothesis 6.5. -/

open Complex Filter MeasureTheory Set

namespace Hilbert16.Maximum

noncomputable def envelope (b w : ℝ) (z : ℂ) : ℝ :=
  (Ioi b).indicator (fun x => Real.exp (-x)) z.re *
    (Ioo (-w/2) (w/2)).indicator (fun _ => 1) z.im

theorem integrable_envelope (b w : ℝ) : Integrable (envelope b w) := by
  have h₁ := (integrableOn_exp_neg_Ioi b).integrable_indicator measurableSet_Ioi
  have h₂ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-w/2) (w/2)) :=
    integrableOn_const (by simp)
  have h := h₁.mul_prod (h₂.integrable_indicator measurableSet_Ioo)
  exact (volume_preserving_equiv_real_prod.integrable_comp_emb
    measurableEquivRealProd.measurableEmbedding).mpr h

theorem integral_envelope (b w : ℝ) (hw : 0 ≤ w) :
    ∫ z, envelope b w z = Real.exp (-b) * w := by
  let f := (Ioi b).indicator (fun x => Real.exp (-x))
  let g := (Ioo (-w/2) (w/2)).indicator (fun _ => (1:ℝ))
  change (∫ z : ℂ, (fun p : ℝ × ℝ => f p.1 * g p.2) (measurableEquivRealProd z)) = _
  rw [volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => f p.1 * g p.2)]
  change (∫ z : ℝ × ℝ, f z.1 * g z.2 ∂volume.prod volume) = _
  rw [integral_prod_mul]
  unfold f g
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioo, integral_exp_neg_Ioi,
    setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, mul_one,
    show w/2 - -w/2 = w by ring, max_eq_left hw]

theorem envelope_nonneg (b w : ℝ) (z : ℂ) : 0 ≤ envelope b w z := by
  unfold envelope
  exact mul_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem envelope_eq {b w : ℝ} {z : ℂ} (hb : b < z.re) (hw : |z.im| < w/2) :
    envelope b w z = Real.exp (-z.re) := by
  unfold envelope
  have h₁ : z.re ∈ Ioi b := hb
  have h₂ : z.im ∈ Ioo (-w/2) (w/2) := by simpa only [mem_Ioo, neg_div] using abs_lt.mp hw
  rw [indicator_of_mem h₁, indicator_of_mem h₂, mul_one]

theorem integrable_strip {Ω : Set ℂ} {b w K : ℝ} {a : ℂ → ℂ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (ha : ContinuousOn a Ω) (hK : 0 ≤ K) (hb : ∀ z ∈ Ω, ‖a z‖ ≤ K * Real.exp (-z.re)) :
    IntegrableOn a Ω ∧ (∫ z in Ω, ‖a z‖) ≤ K * Real.exp (-b) * w := by
  have hg := (integrable_envelope b w).const_mul K
  have h (z : ℂ) (hz : z ∈ Ω) : ‖a z‖ ≤ K * envelope b w z := by
    rw [envelope_eq (hs z hz).1 (hs z hz).2]
    exact hb z hz
  have hi : IntegrableOn a Ω := hg.integrableOn.mono' (ha.aestronglyMeasurable ho.measurableSet)
    ((ae_restrict_mem ho.measurableSet).mono h)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z in Ω, K * envelope b w z := setIntegral_mono_on hi.norm hg.integrableOn ho.measurableSet h
    _ ≤ ∫ z, K * envelope b w z := setIntegral_le_integral hg
      (.of_forall fun z => mul_nonneg hK (envelope_nonneg _ _ z))
    _ = _ := by rw [integral_const_mul, integral_envelope _ _ hw, mul_assoc]

end Hilbert16.Maximum
