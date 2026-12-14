module

public import Hilbert16.Flags.CorrectedDisc

@[expose] public section

/-! Taylor division for a function holomorphic near the
center and almost holomorphic elsewhere. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ}

lemma analytic_dslope {u : ℂ} (ha : AnalyticAt ℂ g u) : AnalyticAt ℂ (dslope g u) u := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

lemma smooth_dslope {u z : ℂ} (ha : AnalyticAt ℂ g u) (hg : ContDiffAt ℝ 1 g z) :
    ContDiffAt ℝ 1 (dslope g u) z := by
  rcases eq_or_ne z u with rfl|h
  · exact (analytic_dslope ha).restrictScalars.contDiffAt
  have hh : AnalyticAt ℂ (fun x : ℂ => (x-u)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)
  refine ((hh.restrictScalars.contDiffAt).mul (hg.sub (contDiffAt_const (c := g u)))).congr_of_eventuallyEq ?_
  exact dslope_eventuallyEq_slope_of_ne g h

lemma dbar_dslope {u z : ℂ} (ha : AnalyticAt ℂ g u) (hg : ContDiffAt ℝ 1 g z) :
    (z-u)*dbar (dslope g u) z = dbar g z := by
  have ht : DifferentiableAt ℂ (fun x : ℂ => x-u) z := differentiableAt_id.sub_const _
  have he : (fun x => (x-u)*dslope g u x) = (fun x => g x-g u) :=
    funext fun x => sub_smul_dslope g u x
  have hh := dbar_mul (ht.restrictScalars ℝ) ((smooth_dslope ha hg).differentiableAt one_ne_zero)
  rw [dbar_eq_zero ht,mul_zero,add_zero,he] at hh
  rw [← hh]
  unfold dbar
  rw [((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const _).fderiv]

structure Bounds (g : ℂ → ℂ) (a r : ℝ) (n : ℕ) (B : ℝ) : Prop where
  pos : 0 < r
  one : r ≤ 1
  analytic : AnalyticAt ℂ g (a:ℂ)
  smooth : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 g z
  value : ∀ z ∈ closedBall (a:ℂ) r,‖g z‖ ≤ B
  defect : ∀ z ∈ closedBall (a:ℂ) r,‖dbar g z‖ ≤ B*‖z-(a:ℂ)‖^n

def cost (r : ℝ) := 2/r + penalty
namespace Bounds
lemma nonneg (h : Bounds g a r n B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.value _ (mem_closedBall_self h.pos.le))

theorem divided (h : Bounds g a r (n+1) B) : Bounds (dslope g (a:ℂ)) a r n (cost r*B) := by
  have hs : ∀ z ∈ closedBall (a:ℂ) r,ContDiffAt ℝ 1 (dslope g (a:ℂ)) z :=
    fun z hz => smooth_dslope h.analytic (h.smooth _ hz)
  have hd : ∀ z ∈ closedBall (a:ℂ) r,‖dbar (dslope g (a:ℂ)) z‖ ≤ B*‖z-(a:ℂ)‖^n := by
    intro z hz
    rcases eq_or_ne z (a:ℂ) with rfl|hn
    · rw [dbar_eq_zero (analytic_dslope h.analytic).differentiableAt,norm_zero]
      exact mul_nonneg h.nonneg (pow_nonneg (norm_nonneg _) _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [← norm_mul,dbar_dslope h.analytic (h.smooth _ hz)]
    exact (h.defect _ hz).trans_eq (by rw [pow_succ];ring)
  have hb : B ≤ cost r*B := by
    refine le_mul_of_one_le_left h.nonneg ?_
    unfold cost
    exact ((le_div_iff₀ h.pos).mpr (by linarith [h.one])).trans (le_add_of_nonneg_right penalty_nonneg)
  refine ⟨h.pos,h.one,analytic_dslope h.analytic,hs,?_,fun z hz =>
    (hd _ hz).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) _))⟩
  intro z hz
  rw [cost,add_mul]
  refine corrected h.pos h.one hs h.nonneg ?_ ?_ hz
  · intro w hw
    have he : ‖w-(a:ℂ)‖ ≤ 1 := by rw [← dist_eq_norm];exact (mem_ball.mp hw).le.trans h.one
    exact (hd _ (ball_subset_closedBall hw)).trans (mul_le_of_le_one_right h.nonneg (pow_le_one₀ (norm_nonneg _) he))
  intro w hw
  have he : ‖w-(a:ℂ)‖ = r := by rwa [← dist_eq_norm]
  rw [div_mul_eq_mul_div,le_div_iff₀ h.pos,← he,mul_comm,← norm_mul,← smul_eq_mul,sub_smul_dslope]
  linarith [norm_sub_le (g w) (g (a:ℂ)),h.value _ (sphere_subset_closedBall hw),h.value _ (mem_closedBall_self h.pos.le)]

end Bounds
end Hilbert16.Flags.DiscEstimate


