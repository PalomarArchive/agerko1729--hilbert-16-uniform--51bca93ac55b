module

public import Hilbert16.CauchyGreen.Mass
public import Hilbert16.Maximum.Envelope

@[expose] public section

/-! Estimates for Cauchy transforms on half-strips. We allow a vector-valued density
to include Fréchet derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

lemma envelope_eq_zero {b w : ℝ} {z : ℂ} (h : ¬ (b < z.re ∧ |z.im| < w / 2)) :
    envelope b w z = 0 := by
  unfold envelope
  rcases not_and_or.mp h with h | h
  · rw [indicator_of_notMem (show z.re ∉ Ioi b from h), zero_mul]
  · have he : z.im ∉ Ioo (-w/2) (w/2) := by simpa only [mem_Ioo, neg_div, ← abs_lt] using h
    rw [indicator_of_notMem he, mul_zero]

lemma envelope_le (b w : ℝ) (z : ℂ) :
    envelope b w z ≤ Real.exp (-b) ∧ envelope b w z ≤ Real.exp (-z.re) := by
  by_cases h : b < z.re ∧ |z.im| < w / 2
  · rw [envelope_eq h.1 h.2]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg h.1.le), le_rfl⟩
  · rw [envelope_eq_zero h]
    exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

lemma envelope_shift (b w : ℝ) {x z : ℂ} (h : ‖x - z‖ < 1) :
    envelope b w x ≤ Real.exp 1 * envelope (b - 1) (w + 2) z := by
  by_cases hx : b < x.re ∧ |x.im| < w / 2
  · have hr := abs_lt.mp ((abs_re_le_norm (x - z)).trans_lt h)
    have hi := abs_lt.mp ((abs_im_le_norm (x - z)).trans_lt h)
    simp only [sub_re, sub_im] at hr hi
    have hb : b - 1 < z.re := by linarith [hx.1]
    have hw : |z.im| < (w + 2) / 2 := by
      rw [abs_lt]
      obtain ⟨_, _⟩ := abs_lt.mp hx.2
      constructor <;> linarith
    rw [envelope_eq hx.1 hx.2, envelope_eq hb hw, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [envelope_eq_zero hx]
    exact mul_nonneg (Real.exp_pos _).le (envelope_nonneg _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- The normalization of Lemma 5.24, in variables suited to differentiation. -/
def correction (a : ℂ → E) (z : ℂ) : E := Real.pi⁻¹ • ∫ v : ℂ, v⁻¹ • a (z - v)

lemma correction_eq (a : ℂ → ℂ) (z : ℂ) :
    correction a z = (mass : ℂ)⁻¹ * transform a z := by
  rw [mass_eq_pi, correction, transform, real_smul, ofReal_inv,
    ← integral_sub_left_eq_self (fun w : ℂ => (z - w)⁻¹ * a w) volume z]
  simp only [sub_sub_cancel, smul_eq_mul]

omit [NormedSpace ℝ E] in
lemma kernel_estimate {A M r : ℝ} (hr : 0 < r) {u : E} {v : ℂ}
    (hA : ‖v‖ ≤ r → ‖u‖ ≤ A) (hM : ‖u‖ ≤ M) :
    ‖v⁻¹ • u‖ ≤ A * nearKernel r v + r⁻¹ * M := by
  rw [norm_smul, norm_inv]
  have h := (norm_nonneg u).trans hM
  by_cases hv : v ∈ closedBall 0 r
  · rw [nearKernel, indicator_of_mem hv, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hA (mem_closedBall_zero_iff.mp hv)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [nearKernel, indicator_of_notMem hv, mul_zero, zero_add]
    have hl : r ≤ ‖v‖ := le_of_not_ge fun hh => hv (mem_closedBall_zero_iff.mpr hh)
    gcongr

variable {a : ℂ → E} {b w K : ℝ}

omit [NormedSpace ℝ E] in
/-- A common integrable majorant when the observation point ranges over a unit ball. -/
lemma exists_dominating (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) (z : ℂ) :
    ∃ d : ℂ → ℝ, Integrable d ∧ ∀ v, ∀ x ∈ ball z 1, ‖v⁻¹ • a (x - v)‖ ≤ d v := by
  let d := fun v => K * Real.exp (-b) * nearKernel 1 v +
    (K * Real.exp 1) * envelope (b - 1) (w + 2) (z - v)
  refine ⟨d, ((nearKernel_integrable 1).const_mul _).add
    (((integrable_envelope _ _).comp_sub_left z).const_mul _), ?_⟩
  intro v x hx
  have h₁ : ‖a (x - v)‖ ≤ K * Real.exp (-b) :=
    (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  have hd : ‖(x - v) - (z - v)‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hx
  have h₂ := (ha (x - v)).trans (mul_le_mul_of_nonneg_left (envelope_shift b w hd) hK)
  simpa only [d, inv_one, one_mul, mul_assoc] using
    kernel_estimate (v := v) zero_lt_one (fun _ => h₁) h₂

lemma correction_norm_le {r A : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) {z : ℂ}
    (hA : ∀ v : ℂ, ‖v‖ ≤ r → ‖a (z - v)‖ ≤ A) :
    ‖correction a z‖ ≤ 2 * r * A + r⁻¹ * K * Real.exp (-b) * w / Real.pi := by
  have h₁ := (nearKernel_integrable r).const_mul A
  have h₂ := (((integrable_envelope b w).comp_sub_left z).const_mul K).const_mul r⁻¹
  have h : ‖∫ v : ℂ, v⁻¹ • a (z - v)‖ ≤
      ∫ v, A * nearKernel r v + r⁻¹ * (K * envelope b w (z - v)) :=
    norm_integral_le_of_norm_le (h₁.add h₂)
      (Eventually.of_forall fun v => kernel_estimate hr (hA v) (ha (z - v)))
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self, integral_envelope _ _ hw, integral_nearKernel hr,
    nearKernel_integral_one] at h
  rw [correction, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp

theorem correction_bound (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) (z : ℂ) :
    ‖correction a z‖ ≤ (2 + w / Real.pi) * K * Real.exp (-b) := by
  have hh : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖a (z - v)‖ ≤ K * Real.exp (-b) :=
    fun _ _ => (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  refine (correction_norm_le hw zero_lt_one ha hh).trans_eq ?_
  ring

/-- Uniform in the imaginary coordinate. -/
theorem correction_tendsto (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) :
    Tendsto (correction a) (comap Complex.re atTop) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun r : ℝ => r⁻¹ * K * Real.exp (-b) * w / Real.pi) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.mul_const K).mul_const (Real.exp (-b))).mul_const w).div_const Real.pi
  obtain ⟨r, hr, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (half_pos hε))).exists
  have ht' : Tendsto (fun z : ℂ => 2 * r * (K * (Real.exp r * Real.exp (-z.re))))
      (comap Complex.re atTop) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => Real.exp (-z.re)) (comap Complex.re atTop) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_comap
    simpa using ((h.const_mul (Real.exp r)).const_mul K).const_mul (2 * r)
  filter_upwards [ht'.eventually_lt_const (half_pos hε)] with z hz
  have hh (v : ℂ) (hv : ‖v‖ ≤ r) : ‖a (z - v)‖ ≤ K * (Real.exp r * Real.exp (-z.re)) := by
    refine (ha _).trans (mul_le_mul_of_nonneg_left ((envelope_le _ _ _).2.trans ?_) hK)
    rw [← Real.exp_add, Real.exp_le_exp, sub_re]
    linarith [le_abs_self v.re, abs_re_le_norm v]
  rw [dist_zero_right]
  linarith [correction_norm_le hw hr ha hh]

theorem correction_conj {a : ℂ → ℂ} (ha : ∀ z, a (conjCLE z) = conjCLE (a z)) (z : ℂ) :
    correction a (conjCLE z) = conjCLE (correction a z) := by
  rw [correction, correction, map_smul]
  congr 1
  have h := conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding
    (fun v : ℂ => v⁻¹ • a (conjCLE z - v))
  rw [← h, conjCLE_apply (∫ v : ℂ, v⁻¹ • a (z - v)), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with v
  change (conjCLE v)⁻¹ • a (conjCLE z - conjCLE v) = _
  rw [← map_sub, ha]
  simp

end Hilbert16.CauchyGreen
