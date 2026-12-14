module

public import Hilbert16.CauchyGreen.JetBounds

@[expose] public section

/-! Finite-order polynomial control of the logarithmic proxy, Eq. (5.32). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

private def expMinus (z : ℂ) := Complex.exp (-z)

private lemma smooth_expMinus {n : ℕ} : ContDiff ℝ n expMinus :=
  contDiff_exp.comp contDiff_id.neg

private lemma norm_jet_expMinus (z : ℂ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i expMinus z‖ = Real.exp (-z.re) * ‖iteratedFDeriv ℝ i expMinus 0‖ := by
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := expMinus) i z 0
  rw [zero_add] at he
  rw [← he, show (fun w => expMinus (w + z)) = fun w => expMinus z • expMinus w by
    ext w; simp [expMinus, Complex.exp_add]]
  rw [iteratedFDeriv_const_smul_apply' smooth_expMinus.contDiffAt, norm_smul, expMinus, norm_exp,
    neg_re]

/-- The jet of the relative error inherits the small factor from the reciprocal of the scale. -/
lemma relative_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Set ℂ} {f e : ℂ → ℂ} {z : ℂ} {A δ : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n f Ω → ContDiffOn ℝ n e Ω → 1 ≤ A → 0 ≤ δ →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i e z‖ ≤ δ) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (relative f e) z‖ ≤
        (δ * Real.exp (-(f z).re)) * (C * A ^ n) := by
  obtain ⟨B, hB, hbound⟩ := jet_compact_bound isOpen_univ
    (smooth_expMinus (n := n)).contDiffOn (isCompact_singleton (x := (0 : ℂ))) (subset_univ _)
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  let C := (2 : ℝ) ^ n * n.factorial * B
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hfac) hB
  refine ⟨C, hC, ?_⟩
  intro Ω f e z A δ ho hz hf he hA hδ hA' hδ' i hi
  have hrec (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (expMinus ∘ f) z‖ ≤
        (n.factorial : ℝ) * (Real.exp (-(f z).re) * B) * A ^ n := by
    have hjn := hj.trans hi
    have h₁ (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ j) : ‖iteratedFDeriv ℝ k f z‖ ≤ A ^ k :=
      (hA' k hk (hk'.trans hjn)).trans (le_self_pow₀ hA (by omega))
    have h₂ (k : ℕ) (hk : k ≤ j) :
        ‖iteratedFDeriv ℝ k expMinus (f z)‖ ≤ Real.exp (-(f z).re) * B := by
      rw [norm_jet_expMinus]
      exact mul_le_mul_of_nonneg_left (hbound 0 rfl k (hk.trans hjn)) (by positivity)
    refine (jet_comp ho isOpen_univ (mapsTo_univ _ _) hz hf smooth_expMinus.contDiffOn hjn h₁ h₂).trans ?_
    gcongr
  refine (jet_mul ho hz he (smooth_expMinus.comp_contDiffOn hf) hi
    (fun j hj => hδ' j (hj.trans hi)) hrec).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ n * δ * ((n.factorial : ℝ) * (Real.exp (-(f z).re) * B) * A ^ n) := by gcongr; norm_num
    _ = _ := by unfold C; ring

/-- The constant is independent of the domains, functions, observation point and jet
sizes. Substituting a polynomial upper bound for A gives (5.32). -/
theorem proxyLog_derivatives (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Set ℂ} {f e : ℂ → ℂ} {z : ℂ} {A δ : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n f Ω → ContDiffOn ℝ n e Ω → 1 ≤ A → 0 ≤ δ →
      (∀ x ∈ Ω, ‖relative f e x‖ < 1) → δ * Real.exp (-(f z).re) ≤ 1 / 2 →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i e z‖ ≤ δ) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (proxyLog f e - f) z‖ ≤
        C * δ * Real.exp (-(f z).re) * A ^ (n * n) := by
  obtain ⟨K, hK, hk⟩ := relative_bound n
  obtain ⟨B, hB, hb⟩ := jet_compact_bound isOpen_ball (log1p_smooth (n := n))
    (isCompact_closedBall (0 : ℂ) (1 / 2)) (closedBall_subset_ball (by norm_num))
  let C := max 2 ((n.factorial : ℝ) * B * K ^ n)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro Ω f e z A δ ho hz hf he hA hδ hr hu hA' hδ' i hi
  let U := δ * Real.exp (-(f z).re)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 1 ≤ K * A ^ n := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hA)
  have hs : ‖relative f e z‖ ≤ U := by
    rw [relative, norm_mul, norm_exp, neg_re]
    exact mul_le_mul_of_nonneg_right (by simpa using hδ' 0 (Nat.zero_le _)) (by positivity)
  have hhalf : ‖relative f e z‖ ≤ 1 / 2 := hs.trans hu
  have heq : proxyLog f e - f = log1p ∘ relative f e := by ext; simp [proxyLog]
  rw [heq, mul_assoc C δ]
  change _ ≤ C * U * A ^ (n * n)
  rcases eq_or_ne i 0 with rfl | hp
  · rw [norm_iteratedFDeriv_zero]
    calc
      _ ≤ (3 / 2) * ‖relative f e z‖ := norm_log_one_add_half_le_self hhalf
      _ ≤ C * U := mul_le_mul (by linarith) hs (norm_nonneg _) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)
  have hm : MapsTo (relative f e) Ω (ball 0 1) := fun x hx => mem_ball_zero_iff.mpr (hr x hx)
  have hc : ContDiffOn ℝ n (relative f e) Ω := he.mul (smooth_expMinus.comp_contDiffOn hf)
  have hd := hk ho hz hf he hA hδ hA' hδ'
  calc
    _ ≤ (i.factorial : ℝ) * B * (U * (K * A ^ n) ^ i) :=
      jet_comp_small ho isOpen_ball hm hz hc log1p_smooth hi (Nat.pos_of_ne_zero hp)
        hU (hu.trans (by norm_num)) hV (fun j _ hj => hd j (hj.trans hi))
        (fun j hj => hb _ (mem_closedBall_zero_iff.mpr hhalf) j (hj.trans hi))
    _ ≤ (n.factorial : ℝ) * B * (U * (K * A ^ n) ^ n) := by
      gcongr
    _ = ((n.factorial : ℝ) * B * K ^ n) * U * A ^ (n * n) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Hilbert16.CauchyGreen
