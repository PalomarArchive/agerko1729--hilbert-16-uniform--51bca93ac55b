module

public import Hilbert16.Flags.ContactQuotient

@[expose] public section

/-! A two-variable holomorphic germ has a uniform
quadratic residual along the second variable. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {H : ℂ × ℂ → ℂ}

def slice (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := fderiv ℂ H p (0,1)

lemma analytic_slice {p : ℂ × ℂ} (ha : AnalyticAt ℂ H p) : AnalyticAt ℂ (slice H) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp ha.fderiv

lemma slice_deriv {z t : ℂ} (ha : AnalyticAt ℂ H (z,t)) :
    HasDerivAt (fun u => H (z,u)) (slice H (z,t)) t :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))

theorem quadratic_slice (ha : AnalyticAt ℂ H (a,0)) :
    ∃ K ≥ 0,∀ᶠ p : ℂ × ℂ in 𝓝 (a,0),‖H p-H (p.1,0)-p.2*slice H (p.1,0)‖ ≤ K*‖p.2‖^2 := by
  obtain ⟨K,J,hj,hK⟩ := ((analytic_slice ha).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hS⟩ := Metric.mem_nhds_iff.mp (inter_mem hj ha.eventually_analyticAt)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ball_mem_nhds _ hr] with p hp
  obtain ⟨z,t⟩ := p
  let F := fun u : ℂ => H (z,u)-u*slice H (z,0)
  have h₀ := mem_closedBall_self (x := (0:ℂ)) (norm_nonneg t)
  have h₁ : t ∈ closedBall 0 ‖t‖ := by simp
  have h (u) (hu : u ∈ closedBall 0 ‖t‖) : (z,u) ∈ J ∧ AnalyticAt ℂ H (z,u) := by
    apply hS
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at hp ⊢
    exact ⟨hp.1,(show ‖u‖ ≤ ‖t‖ by simpa using hu).trans_lt hp.2⟩
  have hd (u) (hu : u ∈ closedBall 0 ‖t‖) : HasDerivAt F (slice H (z,u)-slice H (z,0)) u := by
    have hD := (slice_deriv (h u hu).2).sub ((hasDerivAt_id' u).mul_const (slice H (z,0)))
    rw [one_mul] at hD;exact hD
  have hb (u) (hu : u ∈ closedBall 0 ‖t‖) : ‖deriv F u‖ ≤ (K:ℝ)*‖t‖ := by
    rw [(hd u hu).deriv,← dist_eq_norm]
    refine (hK.dist_le_mul _ (h u hu).1 _ (h 0 h₀).1).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa [Prod.dist_eq] using hu
  have ht := (convex_closedBall 0 ‖t‖).norm_image_sub_le_of_norm_deriv_le (fun u hu => (hd u hu).differentiableAt) hb h₀ h₁
  simpa only [F,zero_mul,sub_zero,sub_right_comm,pow_two,mul_assoc] using ht

end Hilbert16.Flags.DiscEstimate


