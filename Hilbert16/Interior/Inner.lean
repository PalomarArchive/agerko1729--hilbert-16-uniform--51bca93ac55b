module

public import Hilbert16.Interior.Balance

@[expose] public section

/-! # The inner rescaling and remainder at a balance radius (§12.20) -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def errorTerm (m : ℕ) (s : ℂ) (h : ℂ → ℂ) (t : ℂ) := s*t^(m+3)*h (s*t)

def outer (a : Coeff m) (h : ℂ → ℂ) (t : ℂ) := state a t + t^(m+3)*h t

theorem rescale_outer {s : ℂ} (hs : s ≠ 0) (a : Coeff m) (h : ℂ → ℂ) (v γ t : ℂ) :
    v * outer a h (s*t) / s - γ*t =
      child (scaled a s) (errorTerm m s h) (v*s^(m+1)) γ t := by
  unfold outer child errorTerm
  rw [rescale_state hs,mul_pow,pow_succ s (m+2),pow_succ s (m+1)]
  field_simp

theorem error_estimate {H r R C : ℝ} (hr : 0 < r) {s z : ℂ} (hz : ‖z‖ ≤ H)
    (hs : ‖s‖*(H+r) ≤ R) {h : ℂ → ℂ} (ha : AnalyticOnNhd ℂ h (closedBall 0 R))
    (hb : ∀ w ∈ closedBall 0 R, ‖h w‖ ≤ C) :
    AnalyticOnNhd ℂ (errorTerm m s h) (closedBall z r) ∧
      ∀ t ∈ sphere z r, ‖errorTerm m s h t‖ ≤ ‖s‖*((H+r)^(m+3)*C) := by
  have hpos : 0 < H+r := by linarith [norm_nonneg z]
  have ht (t) (ht : t ∈ closedBall z r) : ‖t‖ ≤ H+r := by
    have he := norm_sub_norm_le t z
    rw [mem_closedBall,dist_eq_norm] at ht
    linarith
  have hi (t) (hu : t ∈ closedBall z r) : s*t ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff,norm_mul]
    exact (mul_le_mul_of_nonneg_left (ht t hu) (norm_nonneg _)).trans hs
  refine ⟨fun t hu => (analyticAt_const.mul (analyticAt_id.fun_pow _)).mul
    ((ha _ (hi t hu)).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl),?_⟩
  intro t hu
  have hu' := sphere_subset_closedBall hu
  have h₁ := ht t hu'
  have h₂ := hb _ (hi t hu')
  simp only [errorTerm,norm_mul,norm_pow,mul_assoc]
  gcongr

theorem inner_thresholds (m : ℕ) {H K r R C : ℝ} (hK : 1 ≤ K) (hH : 0 ≤ H)
    (hr : 0 < r) (hR : 0 < R) (hC : 0 ≤ C) :
    ∃ A > 0, ∃ B > A, ∃ c > 0, ∃ M > 0, ∃ δ > 0,
      ∀ (a : Coeff m) (S : ℝ) (s : ℂ), Balance a S → S < δ → s ≠ 0 → S ≤ K*‖s‖ → ‖s‖ ≤ K*S →
      ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h (closedBall 0 R) → (∀ t ∈ closedBall 0 R, ‖h t‖ ≤ C) →
      ∀ z : ℂ, ‖z‖ ≤ H → ∀ L γ : ℂ, L ≠ 0 →
      Regimes m A B c M (scaled a s) (errorTerm m s h) z L γ := by
  obtain ⟨A,hA,B,hB,c,hc,M,hM,ε,hε,he⟩ := thresholds (compact_balanceSet m K)
    (nonzero_balanceSet m hK) hH hr
  let D := (H+r)^(m+3)*C+1
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < K := by linarith
  have hq : 0 < H+r := by positivity
  let δ := min (R/(H+r)) (ε/D) / K
  refine ⟨A,hA,B,hB,c,hc,M,hM,δ,by unfold δ; positivity,?_⟩
  intro a S s ha hS hs hu hl h hf hb z hz L γ hL
  have h' : ‖s‖ ≤ min (R/(H+r)) (ε/D) := by
    rw [mul_comm] at hl
    exact hl.trans ((le_div_iff₀ hp).mp hS.le)
  have h₁ := (le_div_iff₀ hq).mp (h'.trans (min_le_left ..))
  have h₂ := (le_div_iff₀ hD).mp (h'.trans (min_le_right ..))
  obtain ⟨hf',hb'⟩ := error_estimate (m := m) hr hz h₁ hf hb
  apply he _ (ha.compact_range hK hs hu hl) z hz _ hf' _ _ _ hL
  exact fun w hw => (hb' w hw).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg s)).trans h₂)

end Hilbert16.Interior.Scalar
