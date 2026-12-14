module

public import Hilbert16.Interior.Diagonal

@[expose] public section

/-! # Absolute convergence and differentiation of separated weights -/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology NNReal ENNReal

noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ} (D : Diagonal X n) {p q : FPS X}

theorem radius_pos (hp : 0 < p.radius) {g : ℤ → ℝ} {C : ℝ} (h : ∀ i, |g i| ≤ C) :
    0 < (D.series p g).radius := by
  obtain ⟨r,h₀,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have h₁ : 0 < r := by exact_mod_cast h₀
  let s : ℝ≥0 := r/(n+1)
  have hs : 0 < s := div_pos h₁ (by positivity)
  have he : (n+1:ℝ)*(s:ℝ) = r := by
    simp only [s,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    exact mul_div_cancel₀ _ (by positivity)
  refine lt_of_lt_of_le (show (0:ℝ≥0∞) < s by exact_mod_cast hs)
    ((D.series p g).le_radius_of_summable_norm ?_)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg s.coe_nonneg _)) _
    ((p.summable_norm_mul_pow hr).mul_left C)
  intro k
  calc
    _ ≤ (n+1:ℝ)^k * (C*‖p k‖)*(s:ℝ)^k :=
      mul_le_mul_of_nonneg_right (D.series_norm p h k) (pow_nonneg s.coe_nonneg _)
    _ = C*(‖p k‖*(r:ℝ)^k) := by rw [← he,mul_pow]; ring

theorem norm_piece (p : FPS X) (k : ℕ) (x : X) {r : ℝ} (h : ‖x‖ ≤ r) :
    ‖p k (fun _ => x)‖ ≤ ‖p k‖ * r^k := by
  have he : ‖p k (fun _ => x)‖ ≤ ‖p k‖ * ‖x‖^k := by simpa using (p k).le_opNorm (fun _ => x)
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h k) (norm_nonneg _))

theorem sum_analytic (hp : 0 < p.radius) : AnalyticAt ℝ p.sum 0 :=
  ⟨p,p.radius,p.hasFPowerSeriesOnBall hp⟩

/-- A second convergent power series majorizes the derivatives
on a short physical orbit through any sufficiently small x. -/
theorem derivative_of_pieces (hp : 0 < p.radius) (hq : 0 < q.radius)
    (dh : ∀ k x t, HasDerivAt (fun s => p k (fun _ => D.orbit x s))
      (q k (fun _ => D.orbit x t)) t) :
    ∀ᶠ x in 𝓝 (0:X), fderiv ℝ p.sum x (D.velocity x) = q.sum x := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have ha := sum_analytic hp
  filter_upwards [Metric.ball_mem_nhds (0:X) hr₀,ha.eventually_analyticAt,
    (p.hasFPowerSeriesOnBall hp).eventually_hasSum] with x hx hax hs
  have hd := D.orbit_deriv x
  have he : D.orbit x 0 ∈ Metric.ball 0 r := by rwa [D.orbit_zero]
  obtain ⟨d,h₀,hb⟩ := Metric.eventually_nhds_iff.mp (hd.continuousAt (Metric.isOpen_ball.mem_nhds he))
  have ht : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos h₀,h₀⟩
  have hbd (k) (y) (hy : y ∈ Ioo (-d) d) : ‖q k (fun _ => D.orbit x y)‖ ≤ ‖q k‖ * (r:ℝ)^k := by
    apply norm_piece
    have hh := hb (y := y) (by simpa using abs_lt.mpr hy)
    exact (mem_ball_zero_iff.mp hh).le
  have hinit : Summable (fun k => p k (fun _ => D.orbit x 0)) := by
    rw [D.orbit_zero]
    exact hs.summable
  have hsum := hasDerivAt_tsum_of_isPreconnected (q.summable_norm_mul_pow hr')
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => dh k x y) hbd ht hinit ht
  rw [D.orbit_zero] at hsum
  exact (hax.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (D.orbit_zero x).symm).unique hsum

theorem derivative (hp : 0 < p.radius) {g : ℤ → ℝ} {A B : ℝ}
    (h : ∀ i, |g i| ≤ A) (ht : ∀ i, |tangent g i| ≤ B) :
    ∀ᶠ x in 𝓝 (0:X), fderiv ℝ (D.series p g).sum x (D.velocity x) = (D.series p (tangent g)).sum x :=
  D.derivative_of_pieces (D.radius_pos hp h) (D.radius_pos hp ht) (D.piece_deriv p g)

end
end Hilbert16.Interior.Diagonal
