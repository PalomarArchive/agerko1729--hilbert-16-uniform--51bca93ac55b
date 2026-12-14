module

public import Hilbert16.Transfer.Gevrey.Freeze

@[expose] public section

/-! A complex ball with exponentially small radius still supplies
exponential bounds on every fixed finite jet. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer
namespace Gevrey
variable {D X : ℝ}

lemma constant_exp (C : ℝ) (hX : 1 ≤ X) : C ≤ Real.exp (|C| * X) :=
  (le_abs_self C).trans ((le_mul_of_one_le_right (abs_nonneg _) hX).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

lemma cauchy_factor (hD : 0 ≤ D) (hX : 1 ≤ X) (n : ℕ) :
    (1+((n:ℝ)+1)/Real.exp (-(D*X)))^n ≤ Real.exp ((n*(n+1+D))*X) := by
  have hx := Real.one_le_exp (mul_nonneg hD (zero_le_one.trans hX))
  have hy : (n:ℝ)+2 ≤ Real.exp (((n:ℝ)+1)*X) := by
    linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)+1) hX,Real.add_one_le_exp (((n:ℝ)+1)*X)]
  rw [mul_assoc,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,Real.exp_add,Real.exp_neg,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hy (Real.exp_pos (D*X)).le,hx]

end Gevrey

namespace AnalyticSeries
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {f : E → F} {x : E} {r M D X : ℝ} {n k : ℕ}

lemma Bound.exp_jet (h : Bound f x r M) (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hr : Real.exp (-(D*X)) ≤ r) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ Real.exp ((n*(n+1+D))*X)*M := by
  have hp := (Real.exp_pos _).trans_le hr
  rw [mul_comm]
  refine (h.uniform_jet hp hk).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg hp.le))
  refine le_trans ?_ (Gevrey.cauchy_factor hD hX n)
  gcongr

lemma Bound.exp_sum {F : E → ℂ} (h : Bound F x r (Real.exp (M*X))) (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hr : Real.exp (-(D*X)) ≤ r) (n : ℕ) :
    Gevrey.jetSum n F x ≤ Real.exp ((|(n:ℝ)+1| + n*(n+1+D)+M)*X) := by
  refine (Gevrey.jetSum_le (fun k hk => h.exp_jet hD hX hr hk)).trans ?_
  rw [add_mul _ _ X,add_mul _ _ X,Real.exp_add,Real.exp_add,mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (Gevrey.constant_exp _ hX) (by positivity)

end AnalyticSeries
end Hilbert16.Transfer
