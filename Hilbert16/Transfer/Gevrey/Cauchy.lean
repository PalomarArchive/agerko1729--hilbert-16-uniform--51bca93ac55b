module

public import Hilbert16.Transfer.Layer.Cauchy
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

/-! Real jet estimates for the locally holomorphic terms entering a
smooth cutoff. They require only a uniform complex bound on a ball. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.AnalyticSeries
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {f : E → F} {x : E} {r M : ℝ} {n k : ℕ}

lemma Bound.real_jet (h : Bound f x r M) (hr : 0 < r) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ M*(((k:ℝ)+1)/r)^k := by
  have hf := (h.hol x (mem_closedBall_self hr.le)).contDiffAt (n := k)
  have hp : 0 < (k:ℝ)+1 := by positivity
  have h' := h.all (div_pos hr hp) k (u := x) (by
    rw [dist_self,zero_add,← mul_div_assoc,div_le_iff₀ hp]
    linarith)
  rw [← hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  change ‖iteratedFDeriv ℂ k f x‖ ≤ _
  refine h'.trans_eq ?_
  rw [div_eq_mul_inv,← inv_pow,inv_div]

lemma Bound.uniform_jet (h : Bound f x r M) (hr : 0 < r) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ M*(1+((n:ℝ)+1)/r)^n := by
  have hi : (k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr hk
  have hh : 1 ≤ 1+((n:ℝ)+1)/r := le_add_of_nonneg_right (by positivity)
  refine (h.real_jet hr k).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg hr.le))
  refine le_trans ?_ (pow_le_pow_right₀ hh hk)
  gcongr
  exact (div_le_div_of_nonneg_right (by linarith) hr.le).trans (le_add_of_nonneg_left zero_le_one)

end Hilbert16.Transfer.AnalyticSeries
