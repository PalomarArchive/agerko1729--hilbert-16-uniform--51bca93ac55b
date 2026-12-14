module

public import Hilbert16.Flags.DiscRemainder
public import Hilbert16.Transfer.Annular.Radius

@[expose] public section

/-! The same finite division estimate holds at any
exterior point where the value obeys the disc bound. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ} {z : ℂ}

lemma cost_one (hr : 0 < r) (h : r ≤ 1) : 1 ≤ cost r :=
  ((le_div_iff₀ hr).mpr (by linarith)).trans (le_add_of_nonneg_right penalty_nonneg)

lemma Bounds.point (h : Bounds g a r (n+1) B) (hb : ‖g z‖ ≤ B) :
    ‖dslope g (a:ℂ) z‖ ≤ cost r*B := by
  by_cases hz : z ∈ closedBall (a:ℂ) r
  · exact h.divided.value _ hz
  have ht := h.value _ (mem_closedBall_self h.pos.le)
  rw [mem_closedBall,dist_eq_norm,not_le] at hz
  have he := mul_le_mul_of_nonneg_right hz.le (norm_nonneg (dslope g (a:ℂ) z))
  rw [← norm_mul,← smul_eq_mul (z-a),sub_smul_dslope] at he
  have hf : ‖dslope g (a:ℂ) z‖ ≤ 2/r*B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h.pos]
    linarith [norm_sub_le (g z) (g a)]
  exact hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right penalty_nonneg) h.nonneg)

theorem Bounds.external (h : Bounds g a r n B) (hb : ‖g z‖ ≤ B) : ‖rest g a n z‖ ≤ (cost r)^n*B := by
  induction n generalizing g B with
  | zero => simpa [rest] using hb
  | succ n ih =>
    have ht := ih h.divided (h.point hb)
    rw [rest,iterate_succ_apply,pow_succ,mul_assoc]
    exact ht

theorem Bounds.all_points (h : Bounds g a r n B) (hb : ‖g z‖ ≤ B) :
    ‖g z-poly g a n z‖ ≤ ‖z-(a:ℂ)‖^n*((cost r)^n*B) := by
  rw [DiscEstimate.remainder h.analytic,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h.external hb) (by positivity)

lemma vertical_norm (z : ℂ) : ‖z-(z.re:ℂ)‖ = |z.im| := by
  rw [show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
  simp

end Hilbert16.Flags.DiscEstimate

namespace Hilbert16.Defects.Rate
open Flags DiscEstimate
variable {a u v : ℝ} (g : Rate (Ici a))

lemma radius_reverse (hu : a ≤ u) (hv : a ≤ v) (hr : u-v ≤ g.radius u) :
    g.val u ≤ 2*g.val v := by
  rcases le_total u v with h|h
  · linarith [g.mono (convex_Ici _) hu hv h,g.pos hv]
  have hh := g.mono (convex_Ici _) hv hu h
  have he : g.radius u ≤ g.radius v := by
    unfold radius
    have := g.pos hv
    gcongr
  linarith [g.radius_local hv hu (hr.trans he),g.large _ hv]

lemma disc_cost (hu : a ≤ u) (hv : a ≤ v) (hr : u-v ≤ g.radius u) :
    DiscEstimate.cost (g.radius u) ≤ (512+penalty)*(g.val v)^2 := by
  have hh := pow_le_pow_left₀ (g.pos hu).le (g.radius_reverse hu hv hr) 2
  have he := le_mul_of_one_le_right penalty_nonneg (one_le_pow₀ (show 1 ≤ g.val v by linarith [g.large _ hv]) (n := 2))
  simp only [DiscEstimate.cost,radius,one_div,div_inv_eq_mul]
  linarith

end Hilbert16.Defects.Rate


