module

public import Hilbert16.Transfer.Layer.Cauchy
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-! Normalized derivative jets represent a bounded holomorphic
function on a ball of radius independent of the function. -/

noncomputable section

namespace Hilbert16.Transfer.AnalyticSeries

open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {f : E → ℂ} {x : E} {r M : ℝ}

lemma normalized {p : FormalMultilinearSeries ℂ E ℂ} {s : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p x s) (n : ℕ) (y : E) :
    jet f x n (fun _ => y) = p n (fun _ => y) := by
  have hi : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [jet,smul_apply,smul_eq_mul,h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm,nsmul_eq_mul,hi]

def rad (r : ℝ) := (r/Real.exp 1).toNNReal

lemma rad_pos (hr : 0 < r) : 0 < rad r := Real.toNNReal_pos.mpr (by positivity)
lemma rad_eq (hr : 0 < r) : (rad r:ℝ) = r/Real.exp 1 := Real.coe_toNNReal _ (by positivity)

lemma radius {p : FormalMultilinearSeries ℂ E ℂ} (hr : 0 < r)
    (h : ∀ n, ‖p n‖ ≤ M*(Real.exp 1/r)^n) : (rad r:ℝ≥0∞) ≤ p.radius := by
  refine p.le_radius_of_bound M fun n => (mul_le_mul_of_nonneg_right (h n) (by positivity)).trans_eq ?_
  rw [rad_eq hr,mul_assoc,← mul_pow,show Real.exp 1/r*(r/Real.exp 1)=1 by field_simp,one_pow,mul_one]

lemma Bound.series (h : Bound f x r M) (hr : 0 < r) :
    HasFPowerSeriesOnBall f (jet f x) x (rad r) := by
  let p := jet f x
  have hs := radius hr (h.jet_norm hr)
  have hp : (0:ℝ≥0∞) < rad r := ENNReal.coe_pos.mpr (rad_pos hr)
  have hb := p.hasFPowerSeriesOnBall (hp.trans_le hs)
  let g := fun y => f (x+y)
  let V := ball (0:E) (rad r)
  have he (y : E) (hy : y ∈ V) : y ∈ eball 0 p.radius :=
    eball_subset_eball hs (by rwa [eball_coe])
  have hf : AnalyticOnNhd ℂ g V := by
    intro y hy
    have h₀ : x+y ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hy).le.trans (by rw [rad_eq hr]; exact div_le_self hr.le (by simp))
    exact (h.hol _ h₀).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  have hh : AnalyticOnNhd ℂ p.sum V := fun y hy => hb.analyticAt_of_mem (he y hy)
  have hi : g =ᶠ[𝓝 0] p.sum := by
    obtain ⟨q,s,hq⟩ := h.hol _ (mem_closedBall_self hr.le)
    filter_upwards [hq.hasFPowerSeriesAt.eventually_hasSum] with y hy
    rw [FormalMultilinearSeries.sum]
    change f (x+y) = ∑' n, jet f x n (fun _ => y)
    simp only [normalized hq]
    exact hy.tsum_eq.symm
  have hv := hf.eqOn_of_preconnected_of_eventuallyEq hh (convex_ball _ _).isPreconnected
    (mem_ball_self (rad_pos hr)) hi
  refine ⟨hs,hp,fun {y} hy => ?_⟩
  rw [eball_coe] at hy
  change HasSum _ (g y)
  rw [hv hy]
  simpa using hb.hasSum (he y hy)

end Hilbert16.Transfer.AnalyticSeries

