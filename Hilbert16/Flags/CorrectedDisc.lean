module

public import Hilbert16.Maximum.Bounded
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! Maximum estimate on a disc about a real center,
uniform even when the center escapes horizontally. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen Maximum
variable {g : ℂ → ℂ} {a r B M : ℝ}

def penalty := 6 * correctionConstant * Real.exp 2
lemma penalty_nonneg : 0 ≤ penalty := by
  have := correctionConstant_nonneg
  unfold penalty; positivity

theorem corrected (hr : 0 < r) (hu : r ≤ 1)
    (hg : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 g z)
    (hM : 0 ≤ M) (hd : ∀ z ∈ ball (a:ℂ) r,‖dbar g z‖ ≤ M)
    (hb : ∀ z ∈ sphere (a:ℂ) r,‖g z‖ ≤ B) {z : ℂ} (hz : z ∈ closedBall (a:ℂ) r) :
    ‖g z‖ ≤ B + penalty*M := by
  let Ω := ball (a:ℂ) r
  have ho : IsOpen Ω := isOpen_ball
  have he : closure Ω = closedBall (a:ℂ) r := closure_ball _ hr.ne'
  have hs : ∀ w ∈ Ω,a-1 < w.re ∧ w.re < a+1 ∧ |w.im| < 1 := by
    intro w hw
    have hh : ‖w-(a:ℂ)‖ < 1 := by simpa [dist_eq_norm] using (mem_ball.mp hw).trans_le hu
    have ht := (abs_re_le_norm _).trans_lt hh
    have hv := (abs_im_le_norm _).trans_lt hh
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at ht hv
    exact ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2],hv⟩
  have hW : DiffContOnCl ℂ (fun _ : ℂ => (0:ℂ)) Ω := ⟨differentiableOn_const _,continuousOn_const⟩
  have hG : ContDiffOn ℝ 1 g Ω := fun w hw => (hg w (ball_subset_closedBall hw)).contDiffWithinAt
  have hc : ContinuousOn g (closure Ω) := fun w hw => (hg w (he ▸ hw)).continuousAt.continuousWithinAt
  have ha := bounded_corrected (b := a-1) (w := 2) (C := B) (M := M*Real.exp (a+1)) isBounded_ball ho two_pos.le
    (fun w hw => ⟨(hs w hw).1,by simpa using (hs w hw).2.2⟩) hW hG hc (mul_nonneg hM (Real.exp_pos _).le)
    (fun w hw => by
      simp only [zero_re,Real.exp_zero,one_mul,mul_assoc,← Real.exp_add]
      exact (hd w hw).trans (le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr (by linarith [(hs w hw).2.1]))))
    (fun w hw => by simpa using hb w (frontier_ball_subset_sphere hw)) (he.symm ▸ hz)
  have h₁ : Real.exp (a+1)*Real.exp (-(a-1)) = Real.exp 2 := by rw [← Real.exp_add];congr 1;ring
  simp only [zero_re,neg_zero,Real.exp_zero,mul_one] at ha
  refine ha.trans_eq ?_
  rw [penalty,← h₁]
  ring

end Hilbert16.Flags.DiscEstimate

