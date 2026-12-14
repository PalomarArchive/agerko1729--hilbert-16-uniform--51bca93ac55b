module

public import Hilbert16.Flags.InterpolantBounds

@[expose] public section

/-!
# Hitting a complex target without changing lower real jets

On the vertical through the center the two consecutive
kernels differ by the factor iv. Dividing by the first one
recovers the two real coefficients without a parity split.
-/

noncomputable section
open Set Function Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian

def axis (n : ℕ) (v : ℝ) := kernel n (v*I)

theorem axis_norm (n : ℕ) (v : ℝ) : ‖axis n v‖ = |v|^n * Real.exp (v^2) := by
  simp [axis,kernel,Complex.norm_exp,mul_pow,I_sq,← ofReal_pow]

theorem axis_lower (n : ℕ) (v : ℝ) : |v|^n ≤ ‖axis n v‖ := by
  rw [axis_norm]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) (Real.one_le_exp (sq_nonneg _))

theorem axis_ne (n : ℕ) {v : ℝ} (hv : v ≠ 0) : axis n v ≠ 0 :=
  norm_pos_iff.mp ((pow_pos (abs_pos.mpr hv) n).trans_le (axis_lower _ _))

@[simp] theorem mono_axis (n : ℕ) (u v : ℝ) : mono 0 n u 1 (point u v) = axis n v := by
  simp [mono,jet,point,axis]

def weights (n : ℕ) (q : ℝ × ℂ) : ℝ × ℝ :=
  ((q.2 / axis n q.1).re,(q.2 / axis n q.1).im / q.1)

theorem weights_analytic (n : ℕ) {q : ℝ × ℂ} (h : q.1 ≠ 0) : AnalyticAt ℝ (weights n) q := by
  have ha : AnalyticAt ℝ (fun q : ℝ × ℂ => axis n q.1) q :=
    ((analytic 0 n _).restrictScalars (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul analyticAt_const)
  have hf := analyticAt_snd.div ha (axis_ne n h)
  exact ((Complex.reCLM.analyticAt _).comp hf).prod (((Complex.imCLM.analyticAt _).comp hf).div analyticAt_fst h)

theorem weights_bound (n : ℕ) {v : ℝ} (hv : v ≠ 0) (hs : |v| ≤ 1) (w : ℂ) :
    ‖weights n (v,w)‖ ≤ ‖w‖ / |v|^(n+1) := by
  have hp := abs_pos.mpr hv
  have h : ‖w / axis n v‖ ≤ ‖w‖ / |v|^n := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp _) (axis_lower _ _)
  have hb : ‖w‖ / |v|^n ≤ ‖w‖ / |v|^(n+1) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp _) (by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hs)
  rw [weights,Prod.norm_def,max_le_iff]
  constructor
  · exact (abs_re_le_norm _).trans (h.trans hb)
  simp only [Real.norm_eq_abs,abs_div,pow_succ,← div_div]
  exact div_le_div_of_nonneg_right ((abs_im_le_norm _).trans h) hp.le

theorem weights_error (n k : ℕ) {v C : ℝ} (hv : v ≠ 0) (hs : |v| ≤ 1) {w : ℂ}
    (h : ‖w‖ ≤ C * |v|^(k+(n+1))) : ‖weights n (v,w)‖ ≤ C * |v|^k := by
  refine (weights_bound n hv hs w).trans ((div_le_iff₀ (pow_pos (abs_pos.mpr hv) _)).mpr ?_)
  simpa [pow_add,mul_assoc] using h

def amend (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :=
  a.1 * mono k n u 1 z + a.2 * mono k (n+1) u 1 z

theorem amend_analytic (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) : AnalyticAt ℂ (amend k n u a) z :=
  (analyticAt_const.mul (analytic_mono _ _ _ _ _)).add (analyticAt_const.mul (analytic_mono _ _ _ _ _))

theorem amend_symmetric (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    amend k n u a (conj z) = conj (amend k n u a z) := by simp [amend,symmetric_mono]

theorem amend_deriv (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    HasDerivAt (amend k n u a) (amend (k+1) n u a z) z :=
  ((deriv_mono _ _ _ _ _).const_mul (a.1:ℂ)).add ((deriv_mono _ _ _ _ _).const_mul (a.2:ℂ))

theorem amend_returns (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) :
    Tendsto (fun x : ℝ => amend k n u a x) atTop (𝓝 0) := by
  simpa [amend] using ((return_mono k n u zero_lt_one).const_mul (a.1:ℂ)).add
    ((return_mono k (n+1) u zero_lt_one).const_mul (a.2:ℂ))

theorem amend_zero {k n : ℕ} (hk : k < n) (u : ℝ) (a : ℝ × ℝ) : amend k n u a u = 0 := by
  simp [amend,mono,zero_above _ hk,zero_above _ (Nat.lt_succ_of_lt hk)]

theorem amend_value (n : ℕ) (u : ℝ) {v : ℝ} (hv : v ≠ 0) (w : ℂ) :
    amend 0 n u (weights n (v,w)) (point u v) = w := by
  have he : axis (n+1) v = v*I * axis n v := by simp only [axis,kernel,pow_succ']; ring
  simp only [amend,weights,mono_axis,he,← mul_assoc,← ofReal_mul,div_mul_cancel₀ _ hv,← add_mul,re_add_im]
  exact div_mul_cancel₀ _ (axis_ne _ hv)

theorem amend_bound (k n : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (u : ℝ) (a : ℝ × ℝ) (z : ℂ),
    |z.im| ≤ T → ‖amend k n u a z‖ ≤ ‖a‖ * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono k n T
  obtain ⟨N,hN,hn⟩ := bound_mono k (n+1) T
  refine ⟨M+N,add_nonneg hM hN,fun u a z hz => (norm_add_le _ _).trans ?_⟩
  have hh := hm u 1 z (by simpa using hz)
  have hv := hn u 1 z (by simpa using hz)
  simp only [abs_one,one_pow,one_mul] at hh hv
  rw [norm_mul,norm_mul,norm_real,norm_real,mul_add]
  exact add_le_add (mul_le_mul (norm_fst_le _) hh (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le _) hv (norm_nonneg _) (norm_nonneg _))

end Hilbert16.Flags.Gaussian
