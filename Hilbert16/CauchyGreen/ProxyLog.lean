module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Hilbert16.CauchyGreen.Proxy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

/-! Lifting the corrected exponential through its logarithm (§5.25, Step 5). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

/-- Local lifting through the exponential needs only continuity of the chosen logarithm. -/
lemma differentiableOn_continuous_log {L Z : ℂ → ℂ} {D : Set ℂ}
    (ho : IsOpen D) (hL : ContinuousOn L D) (hZ : DifferentiableOn ℂ Z D)
    (he : ∀ z ∈ D, Complex.exp (L z) = Z z) : DifferentiableOn ℂ L D := by
  intro z hz
  have hn : Z z ≠ 0 := (he z hz) ▸ Complex.exp_ne_zero _
  have hc := hL.continuousAt (ho.mem_nhds hz)
  have hsmall : ∀ᶠ w in 𝓝 z, ‖L w - L z‖ < Real.pi := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc _ Real.pi_pos
  have hs : Z z / Z z ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hd := ((differentiableAt_log hs).comp z
    ((hZ.differentiableAt (ho.mem_nhds hz)).div_const (Z z))).add_const (L z)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz, hsmall] with w hw hh
  obtain ⟨hl, hu⟩ := abs_lt.mp ((abs_im_le_norm _).trans_lt hh)
  change L w = Complex.log (Z w / Z z) + L z
  rw [← he w hw, ← he z hz, ← Complex.exp_sub, Complex.log_exp hl hu.le, sub_add_cancel]

def relative (f e : ℂ → ℂ) (z : ℂ) : ℂ := e z * Complex.exp (-f z)

def log1p (z : ℂ) : ℂ := Complex.log (1 + z)

/-- The corrected scale is exp(f) + e. -/
def proxyLog (f e : ℂ → ℂ) (z : ℂ) : ℂ := f z + log1p (relative f e z)

lemma log1p_smooth {n : ℕ} : ContDiffOn ℝ n log1p (ball 0 1) := by
  intro z hz
  have h : 1 + z ∈ slitPlane := mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hc : ContDiffAt ℂ n log1p z :=
    (contDiffAt_log h).comp z (contDiffAt_const.add contDiffAt_id)
  exact (hc.restrict_scalars ℝ).contDiffWithinAt

variable {f e : ℂ → ℂ} {Ω D : Set ℂ} {z : ℂ}

lemma relative_norm (f e : ℂ → ℂ) (z : ℂ) :
    ‖relative f e z‖ = ‖e z‖ / ‖Complex.exp (f z)‖ := by
  simp [relative, Complex.exp_neg, div_eq_mul_inv]

lemma exp_proxyLog (h : ‖relative f e z‖ < 1) :
    Complex.exp (proxyLog f e z) = Complex.exp (f z) + e z := by
  have hs := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one h)
  rw [proxyLog, Complex.exp_add, log1p, Complex.exp_log hs, relative, Complex.exp_neg,
    mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

lemma proxyLog_bound (h : ‖relative f e z‖ ≤ 1 / 2) :
    ‖proxyLog f e z - f z‖ ≤ 3 / 2 * (‖e z‖ / ‖Complex.exp (f z)‖) := by
  rw [proxyLog, add_sub_cancel_left, ← relative_norm]
  exact norm_log_one_add_half_le_self h

lemma proxyLog_conj (hf : f (conjCLE z) = conjCLE (f z))
    (he : e (conjCLE z) = conjCLE (e z)) (h : ‖relative f e z‖ < 1) :
    proxyLog f e (conjCLE z) = conjCLE (proxyLog f e z) := by
  have hs := slitPlane_arg_ne_pi (mem_slitPlane_of_norm_lt_one h)
  have hv : relative f e (conjCLE z) = conjCLE (relative f e z) := by
    rw [relative, relative, hf, he]
    simp [← Complex.exp_conj]
  rw [proxyLog, hf, hv, proxyLog]
  simp only [log1p, conjCLE_apply, map_add, ← Complex.log_conj _ hs, map_one]

theorem proxyLog_regular {n : ℕ} (ho : IsOpen D) (hs : D ⊆ Ω)
    (hf : ContDiffOn ℝ n f Ω) (he : ContDiffOn ℝ n e Ω)
    (h : ∀ z ∈ Ω, ‖relative f e z‖ < 1)
    (hd : DifferentiableOn ℂ (fun z => Complex.exp (f z) + e z) D) :
    ContDiffOn ℝ n (proxyLog f e) Ω ∧ DifferentiableOn ℂ (proxyLog f e) D := by
  have hu : ContDiffOn ℝ n (relative f e) Ω := he.mul (contDiff_exp.comp_contDiffOn hf.neg)
  have ht : MapsTo (relative f e) Ω (ball 0 1) := fun z hz => mem_ball_zero_iff.mpr (h z hz)
  have hc : ContDiffOn ℝ n (proxyLog f e) Ω := hf.add (log1p_smooth.comp hu ht)
  exact ⟨hc, differentiableOn_continuous_log ho (hc.continuousOn.mono hs) hd
    (fun z hz => exp_proxyLog (h z (hs hz)))⟩

end Hilbert16.CauchyGreen
