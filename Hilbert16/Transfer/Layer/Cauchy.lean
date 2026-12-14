module

public import Hilbert16.Transfer.Slow.Region
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

/-! Multivariable Cauchy bounds, derived one derivative at a time. -/

noncomputable section

namespace Hilbert16.Transfer.AnalyticSeries

open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {f : E → F} {x : E} {r M : ℝ}

structure Bound (f : E → F) (x : E) (r M : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ f (closedBall x r)
  norm : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M

omit [CompleteSpace F] in
lemma Bound.nonneg (h : Bound f x r M) (hr : 0 ≤ r) : 0 ≤ M :=
  (norm_nonneg _).trans (h.norm x (mem_closedBall_self hr))

omit [CompleteSpace F] in
lemma Bound.first (h : Bound f x r M) (hr : 0 < r) : ‖fderiv ℂ f x‖ ≤ M/r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (h.nonneg hr.le) hr.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let S := fun z : ℂ => x + z • v
  have he (z : ℂ) : HasDerivAt S v z := by
    simpa only [one_smul] using (((hasDerivAt_id' z).smul_const v).const_add x)
  have hk (z : ℂ) (hz : z ∈ closedBall 0 (r/‖v‖)) : S z ∈ closedBall x r := by
    unfold S
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact (le_div_iff₀ hp).mp (mem_closedBall_zero_iff.mp hz)
  have hd (z : ℂ) (hz : z ∈ closedBall 0 (r/‖v‖)) :=
    (h.hol _ (hk z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z (he z)
  have hg : DiffContOnCl ℂ (f ∘ S) (ball 0 (r/‖v‖)) :=
    ⟨fun z hz => (hd z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
     fun z hz => (hd z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hr hp) hg
    (fun z hz => h.norm _ (hk z (sphere_subset_closedBall hz)))
  rw [(hd 0 (mem_closedBall_self (by positivity))).deriv, show S 0 = x by simp [S]] at hh
  exact hh.trans_eq (by field_simp)

lemma Bound.all (h : Bound f x r M) {d : ℝ} (hd : 0 < d) (n : ℕ) {u : E}
    (hu : dist u x + (n:ℝ)*d ≤ r) : ‖iteratedFDeriv ℂ n f u‖ ≤ M/d^n := by
  induction n generalizing u with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact h.norm _ (by simpa using hu)
  | succ n ih =>
    have hk (z : E) (hz : z ∈ closedBall u d) : dist z x + (n:ℝ)*d ≤ r := by
      rw [Nat.cast_succ] at hu
      change dist z u ≤ d at hz
      linarith [dist_triangle z u x]
    have h' : Bound (iteratedFDeriv ℂ n f) u d (M/d^n) := by
      refine ⟨fun z hz => ?_,fun z hz => ih (hk z hz)⟩
      have ht := h.hol z ((le_add_of_nonneg_right (by positivity)).trans (hk z hz))
      exact ((ht.contDiffAt (n := ⊤)).iteratedFDeriv_right (m := ⊤) le_top).analyticAt
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,← div_div]
    exact h'.first hd

def jet (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n f x

lemma Bound.jet_norm (h : Bound f x r M) (hr : 0 < r) (n : ℕ) :
    ‖jet f x n‖ ≤ Real.exp 1*M*(Real.exp 1/r)^n := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hd := h.all (div_pos hr hp) n (u := x) (by
    rw [dist_self,zero_add,← mul_div_assoc,div_le_iff₀ hp]
    linarith)
  have ht := Real.pow_div_factorial_le_exp _ hp.le n
  rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul,mul_one]] at ht
  rw [jet,norm_smul,norm_inv,Complex.norm_natCast]
  have hm := h.nonneg hr.le
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (M/(r/((n:ℝ)+1))^n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = M/r^n * (((n:ℝ)+1)^n / n.factorial) := by rw [div_pow,div_div_eq_mul_div]; ring
    _ ≤ M/r^n * (Real.exp 1^n * Real.exp 1) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [div_pow]; ring

end Hilbert16.Transfer.AnalyticSeries

