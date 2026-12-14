module

public import Hilbert16.Transfer.Slow.Taylor
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! Filling a removable singularity and bounding Taylor errors,
including points lying outside the word's individual disc. -/

noncomputable section

namespace Hilbert16.Transfer.Slow.Taylor
open Set Filter Topology Metric
variable {f : ℂ → ℂ} {r M : ℝ} {z : ℂ}

def fill (f : ℂ → ℂ) := Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f)

lemma fill_eq (hz : z ≠ 0) : fill f z = f z := Function.update_of_ne hz _ _

lemma disc_fill (hr : 0 < r)
    (h : ∀ z, z ≠ 0 → ‖z‖ ≤ r → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) : Disc (fill f) r M := by
  have he (z : ℂ) (hz : z ∈ ball 0 r \ {0}) := h z hz.2 (mem_ball_zero_iff.mp hz.1).le
  have ht : DifferentiableOn ℂ (fill f) (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr)
      (fun _ hz => (he _ hz).1.differentiableAt.differentiableWithinAt)
      ⟨M,by rintro _ ⟨z,hz,rfl⟩; exact (he z hz).2⟩
  have ha := ht.analyticAt (ball_mem_nhds 0 hr)
  refine ⟨hr,fun z hz => ?_,fun z hz => ?_⟩
  · by_cases hh : z=0
    · rwa [hh]
    exact (h _ hh hz).1.congr ((eventually_ne_nhds hh).mono fun w hw => (fill_eq hw).symm)
  by_cases hh : z=0
  · subst z
    refine le_of_tendsto (ha.continuousAt.norm.tendsto.mono_left (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr),self_mem_nhdsWithin] with u hu hu'
    exact (fill_eq hu') ▸ (he u ⟨hu,hu'⟩).2
  rw [fill_eq hh]; exact (h z hh hz).2

lemma Disc.globally (h : Disc f r M) (hz : ‖f z‖ ≤ M) (n : ℕ) :
    ‖f z - expand f n z‖ ≤ 2*M*(4*(‖z‖/r))^n := by
  let t := ‖z‖/r
  have hp := h.nonneg
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) h.pos.le
  have hi (k) : t^k ≤ (4*t)^k := pow_le_pow_left₀ ht (by linarith) k
  by_cases he : t ≤ 1/2
  · exact (h.truncate he n).trans (mul_le_mul_of_nonneg_left (hi n) (by positivity))
  have hh : 2 ≤ 4*t := by linarith
  change _ ≤ 2*M*(4*t)^n
  induction n with
  | zero => simp only [expand,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one]; linarith
  | succ n ih =>
    rw [show expand f (n+1) z = expand f n z + term f n*z^n from Finset.sum_range_succ _ _,sub_add_eq_sub_sub]
    have he' : ‖term f n*z^n‖ ≤ M*(4*t)^n := by
      rw [norm_mul,norm_pow]
      calc
        _ ≤ M/r^n*‖z‖^n := mul_le_mul_of_nonneg_right (h.coefficient n) (by positivity)
        _ = M*t^n := by unfold t; rw [div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hi n) hp
    refine ((norm_sub_le _ _).trans (add_le_add ih he')).trans ?_
    rw [pow_succ]
    have := mul_nonneg hp (pow_nonneg (by linarith : 0 ≤ 4*t) n)
    linarith [mul_le_mul_of_nonneg_left hh this]

end Hilbert16.Transfer.Slow.Taylor

