module

public import Hilbert16.Defects.Targets

@[expose] public section

/-! Uniform comparisons. M, c, ρ can be fixed first. N, K, R, a and the
requested growth loss B affect the threshold and prefactors only. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K}

namespace Weight

/-- Estimates for a defect with rate a, in uncorrected coordinates. -/
structure Estimates (H : Weight A N) (M c ρ R a B T : ℝ) : Prop where
  envelope : Real.exp (A.τ.val A.u / 2) ≤ H.U
  tube : 1 ≤ K * A.η → |A.t| * A.T ≤ K → A.V ≤ (factor K + 1) * H.U
  collar : ∀ v ∈ S, T ≤ A.τ.val v → A.g.speed v ≤ R * A.τ.speed v →
    ∀ y, c * Real.exp (A.τ.val v) * A.g.speed v / (A.g.speed v + A.τ.speed v) ≤ y →
      ρ * y ≤ A.x → A.x * A.g.weight v ≤ collarFactor K R c ρ * H.U
  central : (∀ v ∈ S, A.g.speed v ≤ M * A.g.val v * A.τ.speed v) →
    A.x ≤ M * Real.exp (A.τ.val A.u) * A.η →
    ∀ v ∈ S, T ≤ A.g.val v → ∀ y, c * Real.exp (A.τ.val v) ≤ y → ρ * y ≤ A.x →
      A.x * Real.exp (exponent M c ρ * A.g.val v) ≤ a * H.U
  growth : T ≤ A.g.val A.u → B * (1 + A.x + A.τ.val A.u) ≤ a * H.U
  difference : T ≤ A.g.val A.u → B ≤ H.R - A.τ.val A.u

/-- Propositions 5.9, 5.10, 5.13, Lemmas 5.16–5.17 and the whole-band
comparison of §5.19. For the latter take x to be the real part of the
current scale. The same two regimes bound the difference from below, so
this argument does not need a case split by the free indices. -/
theorem estimates {c ρ R a B : ℝ} (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ)
    (hK : 2 ≤ K) (hN : 2 ≤ N) (hR : 0 ≤ R) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ T : ℝ, ∀ {S : Set ℝ} (A : Point S K) (H : Weight A N),
      T ≤ A.τ.val A.u → H.Valid M → H.Estimates M c ρ R a B T := by
  let D := 16 * (factor K + 1)
  have hD : 0 < D := by unfold D; have := factor_nonneg K; positivity
  obtain ⟨t,ht⟩ := core hK hN
  have hp := poly_exp (4 * B / a) 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hq := poly_exp (2 * B * D / a) 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hr := poly_exp (D / a) 0 (exponent_pos M c ρ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop t).and
    ((eventual_window (shift K c ρ) R).and ((eventual_speed hR).and
      ((eventually_ge_atTop (B + K ^ 3)).and (hp.and (hq.and hr))))))
  refine ⟨T, fun A H hτ h => ?_⟩
  obtain ⟨ht',hw,hm,hb,hp',hq',_⟩ := hT _ hτ
  have h₀ := ht A H ht' h
  have hlog : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8 :=
    (le_add_of_nonneg_left (le_max_left _ _)).trans hw.1
  refine ⟨h₀.envelope, h₀.tube, ?_, ?_, ?_, ?_⟩
  · intro v hv hv' hs y hy hyr
    obtain ⟨hw,hg⟩ := (hT _ hv').2.1
    exact h₀.collar hR hc hρ hv hw hg hm hs hy hyr
  · intro hadj hx v hv hv' y hy hyr
    have he := (hT _ hv').2.2.2.2.2.2
    rw [pow_zero, mul_one, div_le_iff₀ ha] at he
    have h₁ := h₀.central hM hc hρ hv hlog hadj hx hy hyr
    let z := exponent M c ρ * A.g.val v
    rw [show 2 * exponent M c ρ * A.g.val v = z + z by unfold z; ring, Real.exp_add] at h₁
    apply (mul_le_mul_iff_right₀ (Real.exp_pos z)).mp
    calc
      _ = A.x * (Real.exp z * Real.exp z) := by unfold z; ring
      _ ≤ D * H.U := h₁
      _ ≤ Real.exp z * a * H.U := mul_le_mul_of_nonneg_right he H.pos.le
      _ = _ := by ring
  · intro hg
    have he := (hT _ hg).2.2.2.2.2.1
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ ha, one_div_mul_eq_div] at hp'
    rw [pow_zero, mul_one, one_div_mul_eq_div] at hq' he
    have hw : 2 * B * D / a ≤ Real.exp (min (A.g.val A.u / 2) (A.τ.val A.u)) := by
      rcases le_total (A.g.val A.u / 2) (A.τ.val A.u) with hl | hl
      · rwa [min_eq_left hl]
      rw [min_eq_right hl]
      exact hq'.trans (Real.exp_le_exp.mpr (by linarith [A.one_le_τ]))
    have h₁ : 2 * B * A.x ≤ a * H.U := by
      have ht := (mul_le_mul_of_nonneg_left hw A.nonneg).trans h₀.growth
      change A.x * (2 * B * D / a) ≤ D * H.U at ht
      rw [← mul_div_assoc, div_le_iff₀ ha] at ht
      apply (mul_le_mul_iff_right₀ hD).mp
      linarith
    linarith [mul_le_mul_of_nonneg_right h₀.envelope ha.le, mul_le_mul_of_nonneg_left A.one_le_τ hB]
  · intro hg
    have hg' := (hT _ hg).2.2.2.1
    exact (le_min (by linarith) (by linarith [pow_nonneg A.K_pos.le 3])).trans h₀.difference

end Weight
end Hilbert16.Defects

