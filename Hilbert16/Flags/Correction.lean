module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Hilbert16.Flags.Buffer
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# Uniform side corrections

Real exponents are allowed to vary in a fixed interval. We compare
two exponents by the Lipschitz bound for cosine and the tangent
inequality for the exponential, avoiding differentiation in the exponent.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

def correction (K : ℝ) (z : ℂ) := Complex.exp (z - K * Complex.log z)

theorem correction_eq (K : ℝ) {z : ℂ} (hz : z ≠ 0) :
    correction K z = Complex.exp z / z ^ (K : ℂ) := by
  rw [correction, Complex.exp_sub, Complex.cpow_def_of_ne_zero hz, mul_comm]

theorem correction_analytic {z : ℂ} (hz : 0 < z.re) (K : ℝ) :
    AnalyticAt ℂ (correction K) z :=
  (analyticAt_id.sub (analyticAt_const.mul (analyticAt_clog (Or.inl hz)))).cexp

theorem correction_deriv {v : ℝ} {F : ℝ → ℂ} {H : ℂ} (hf : HasDerivAt F H v)
    (hz : 0 < (F v).re) (K : ℝ) :
    HasDerivAt (fun t => correction K (F t))
      (correction K (F v) * (1 - K / F v) * H) v := by
  have h := (hf.sub ((hf.clog_real (Or.inl hz)).const_mul (K:ℂ))).cexp
  convert h using 1 <;> simp only [correction, Pi.sub_apply]
  ring

theorem norm_correction (K : ℝ) {z : ℂ} (hz : 0 < ‖z‖) :
    ‖correction K z‖ = ‖Complex.exp z‖ / ‖z‖^K := by
  simp [correction, Complex.norm_exp, Complex.log_re, Real.rpow_def_of_pos hz,
    Real.exp_sub, mul_comm]

theorem re_correction (K : ℝ) (z : ℂ) :
    (correction K z).re = ‖correction K z‖ * Real.cos (z.im - K*z.arg) := by
  simp [correction, Complex.norm_exp, Complex.exp_re, Complex.log_im]

/-- Quantitative positivity up to and including the vertical direction. -/
theorem shifted_cosine {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K : ℝ} (hk : 2 ≤ K) (hs : 2*K ≤ ‖z‖) :
    |z.arg| ≤ Real.cos (z.im-K*z.arg) ∧ 1 ≤ 2*‖z‖*Real.cos (z.im-K*z.arg) := by
  have hn : 0 < ‖z‖ := by linarith
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hz.le
  have hsin : |Real.sin z.arg| = |z.im| / ‖z‖ := by rw [Complex.sin_arg, abs_div, abs_of_pos hn]
  have hlo : |z.im| ≤ |z.arg| * ‖z‖ := by
    rw [← div_le_iff₀ hn, ← hsin]
    exact Real.abs_sin_le_abs
  have hhi : |z.arg| * ‖z‖ ≤ 2 * |z.im| := by
    have hh : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    have hp := (mul_le_mul_of_nonneg_right hh (abs_nonneg z.arg)).trans (Real.mul_abs_le_abs_sin ha)
    rw [hsin, le_div_iff₀ hn] at hp
    linarith
  have hK : 0 ≤ K*|z.arg| := mul_nonneg (by linarith) (abs_nonneg _)
  have hle : K*|z.arg| ≤ |z.im| := by
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.arg)]
  have he : Real.cos (z.im-K*z.arg) = Real.cos (|z.im|-K*|z.arg|) := by
    by_cases h : 0 ≤ z.im
    · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
    rw [abs_of_neg (not_le.mp h), abs_of_neg (Complex.arg_neg_iff.mpr (not_le.mp h)),
      show -z.im - K*(-z.arg) = -(z.im-K*z.arg) by ring, Real.cos_neg]
  have hc := (cos_right_angle (sub_nonneg.mpr hle) ((sub_le_self _ hK).trans ht)).1
  rw [← he] at hc
  have hu : |z.arg| ≤ Real.cos (z.im-K*z.arg) := by
    linarith [mul_le_mul_of_nonneg_right hk (abs_nonneg z.arg)]
  refine ⟨hu, ?_⟩
  by_cases he : 1/2 ≤ |z.im|
  · linarith [mul_le_mul_of_nonneg_right hu hn.le]
  have hcos : 1/4 ≤ Real.cos (z.im-K*z.arg) := by linarith [Real.two_le_pi]
  linarith [mul_le_mul_of_nonneg_left hcos hn.le]

theorem correction_lower {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K : ℝ} (hk : 2 ≤ K) (hs : 2*K ≤ ‖z‖) :
    ‖Complex.exp z‖ / (2*‖z‖^(K+1)) ≤ (correction K z).re := by
  have hn : 0 < ‖z‖ := by linarith
  have hh := (shifted_cosine hz ht hk hs).2
  have hp : 0 < ‖z‖ ^ K := Real.rpow_pos_of_pos hn K
  rw [re_correction, norm_correction K hn, Real.rpow_add hn, Real.rpow_one]
  field_simp
  exact hh

theorem correction_compare {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K K' : ℝ} (hk : 2 ≤ K) (hle : K ≤ K') (hs : 2*K' ≤ ‖z‖) (hl : 2 ≤ Real.log ‖z‖) :
    (1+2*(K'-K)) * (correction K' z).re ≤ (1+(K'-K)) * (correction K z).re := by
  have hn : 0 < ‖z‖ := by linarith
  have hδ := sub_nonneg.mpr hle
  have hbase := (shifted_cosine hz ht hk (by linarith)).1
  have hc : Real.cos (z.im-K'*z.arg) ≤ (1+(K'-K))*Real.cos (z.im-K*z.arg) := by
    have hh := Real.abs_cos_sub_cos_le (z.im-K'*z.arg) (z.im-K*z.arg)
    rw [show z.im-K'*z.arg-(z.im-K*z.arg) = -(K'-K)*z.arg by ring,
      abs_mul, abs_neg, abs_of_nonneg hδ] at hh
    linarith only [le_of_abs_le hh, mul_le_mul_of_nonneg_left hbase hδ]
  have hp : (1+2*(K'-K)) * ‖z‖^K ≤ ‖z‖^K' := by
    have he : 1+2*(K'-K) ≤ ‖z‖^(K'-K) := by
      rw [Real.rpow_def_of_pos hn]
      linarith [Real.add_one_le_exp (Real.log ‖z‖ * (K'-K)), mul_le_mul_of_nonneg_right hl hδ]
    calc
      _ ≤ ‖z‖^(K'-K) * ‖z‖^K := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]
  have hh : (1+2*(K'-K)) * ‖correction K' z‖ ≤ ‖correction K z‖ := by
    rw [norm_correction _ hn, norm_correction _ hn]
    field_simp
    exact hp
  have hc' : 0 ≤ Real.cos (z.im-K'*z.arg) :=
    (abs_nonneg _).trans (shifted_cosine hz ht (hk.trans hle) hs).1
  rw [re_correction, re_correction]
  linarith only [mul_le_mul_of_nonneg_right hh hc',
    mul_le_mul_of_nonneg_left hc (norm_nonneg (correction K z))]

theorem Vertical.norm_bounds {β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}
    (h : Vertical g w F x d) (hx : Tendsto x g atTop) (hw : Width g w d) (M : ℝ) :
    ∀ᶠ p in slab g w, M ≤ (sample F p).re ∧ x p.1/2 ≤ ‖sample F p‖ ∧ ‖sample F p‖ ≤ 2*x p.1 := by
  obtain ⟨C,hC⟩ := ((h.displacement_bigO.trans (offset_bound d)).trans
    (hw.comp_tendsto slab_fst)).bound
  filter_upwards [hC, slab_fst.eventually (hx.eventually_ge_atTop (max (2*|C|) (M+C)))]
    with p hp hx
  change ‖sample F p - base x p‖ ≤ C*‖(1:ℝ)‖ at hp
  rw [norm_one, mul_one] at hp
  have hh := (Complex.abs_re_le_norm _).trans hp
  simp only [Complex.sub_re, base, Complex.ofReal_re, abs_le] at hh
  have hl : (sample F p).re ≤ ‖sample F p‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  have hx0 : 0 ≤ x p.1 := by linarith [abs_nonneg C]
  have hu := (norm_sub_norm_le (sample F p) (base x p)).trans hp
  simp only [base, Complex.norm_real, Real.norm_of_nonneg hx0] at hu
  exact ⟨by linarith, by linarith [le_abs_self C], by linarith [le_abs_self C]⟩

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)

def corr (i : Fin (n+1)) (K : ℝ) : VPath β := fun a v => correction K (R.P i a v)

def margin (i : Fin (n+1)) (K : ℝ) (a : β) := R.Z i a / (4*(2*R.F i a)^(K+1))

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem correction_upper (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, ∀ K : ℝ, 2 ≤ K →
      ‖sample (R.corr i K) p‖ ≤ 8*R.Z i p.1 / R.F i p.1^2 := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh, h.amplitude hw hb, slab_fst.eventually ((R.grows i).1.eventually_ge_atTop 2)]
    with p hp ha hf K hk
  let z := sample (R.P i) p
  have hn : 1 ≤ ‖z‖ := (by linarith : 1 ≤ R.F i p.1/2).trans hp.2.1
  have hpow : (R.F i p.1/2)^2 ≤ ‖z‖^K := by
    calc
      _ ≤ ‖z‖^2 := pow_le_pow_left₀ (by linarith) hp.2.1 _
      _ = ‖z‖^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ ‖z‖^K := Real.rpow_le_rpow_of_exponent_le hn hk
  change ‖correction K z‖ ≤ _
  rw [norm_correction _ (zero_lt_one.trans_le hn)]
  calc
    _ ≤ (2*R.Z i p.1)/(R.F i p.1/2)^2 := div_le_div₀ (by exact mul_nonneg two_pos.le (R.Z_pos _ _).le)
      ha.2 (by positivity) hpow
    _ = _ := by ring

theorem correction_buffer (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U,
      0 < R.margin i U p.1 ∧ R.margin i U p.1 ≤ (sample (R.corr i K) p).re := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh.filter_mono inf_le_left, (h.amplitude hw hb).filter_mono inf_le_left,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop (4*U)), R.in_sector]
    with p hp ha hf ht K hk
  let z := sample (R.P i) p
  have hz : 0 < z.re := zero_lt_one.trans_le hp.1
  have hs : 2*K ≤ ‖z‖ := (by linarith [hk.2] : 2*K ≤ R.F i p.1/2).trans hp.2.1
  have hn : 1 ≤ ‖z‖ := (by linarith [hk.1] : 1 ≤ 2*K).trans hs
  have hf' : 1 ≤ 2*R.F i p.1 := hn.trans hp.2.2
  have hpow : ‖z‖^(K+1) ≤ (2*R.F i p.1)^(U+1) :=
    (Real.rpow_le_rpow (norm_nonneg z) hp.2.2 (by linarith [hk.1])).trans
      (Real.rpow_le_rpow_of_exponent_le hf' (by linarith [hk.2]))
  have he := R.Z_pos i p.1
  unfold margin
  refine ⟨by positivity, ?_⟩
  calc
    _ = (R.Z i p.1 / 2) / (2*(2*R.F i p.1)^(U+1)) := by ring
    _ ≤ ‖Complex.exp z‖ / (2*‖z‖^(K+1)) :=
      div_le_div₀ (norm_nonneg _) ha.1 (by positivity) (by linarith)
    _ ≤ _ := correction_lower hz ht hk.1 hs

theorem correction_drop (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K K' : ℝ, 2 ≤ K → K ≤ K' → K' ≤ U →
      (K'-K) / (1+2*(K'-K)) * (sample (R.corr i K) p).re ≤
        (sample (R.corr i K) p).re - (sample (R.corr i K') p).re := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh.filter_mono inf_le_left, R.in_sector,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop (max (4*U) (2*Real.exp 2)))]
    with p hp ht hf K K' hk hle hu
  let z := sample (R.P i) p
  obtain ⟨hf,hf'⟩ := max_le_iff.mp hf
  have hz : 0 < z.re := zero_lt_one.trans_le hp.1
  have hs : 2*K' ≤ ‖z‖ := (by linarith : 2*K' ≤ R.F i p.1/2).trans hp.2.1
  have he : Real.exp 2 ≤ ‖z‖ := (by linarith : Real.exp 2 ≤ R.F i p.1/2).trans hp.2.1
  have hc := correction_compare hz ht hk hle hs
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he)
  change (K'-K) / (1+2*(K'-K)) * (correction K z).re ≤ (correction K z).re - (correction K' z).re
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith only [hc]

end Smooth
end Layout.Ray
end Hilbert16.Flags
