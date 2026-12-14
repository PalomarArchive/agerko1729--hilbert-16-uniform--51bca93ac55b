module

public import Hilbert16.Transfer.Gevrey.JetBounds
public import Hilbert16.Transfer.Gevrey.Truncate

@[expose] public section

/-! A bound for the jet of a cutoff difference, uniform in the
index and in the frozen multiplier (of norm at most one). -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → ℝ} {x : E} {n k : ℕ} {H : ℝ}

private def transition (z : ℝ) : ℂ := Real.smoothTransition z

private lemma transition_smooth (n : ℕ) : ContDiff ℝ n transition :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

private lemma transition_bound (n : ℕ) : ∃ B ≥ (1:ℝ), ∀ t k, k ≤ n → ‖iteratedFDeriv ℝ k transition t‖ ≤ B := by
  let M := fun t => ∑ i ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ i transition t‖
  have hm : Continuous M := continuous_finsetSum _ (fun i _ => (transition_smooth i).continuous_iteratedFDeriv'.norm)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hm.continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun t k hk => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · refine le_trans ?_ ((hB (mem_image_of_mem M ht)).trans (le_max_right _ _))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j transition t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rcases eq_or_ne k 0 with rfl|hk
  · rw [norm_iteratedFDeriv_zero,transition,Complex.norm_real,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans (le_max_left _ _)
  obtain ⟨c,he⟩ : ∃ c, transition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h|h
    · refine ⟨0,?_⟩
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with w hw
      rw [transition,Real.smoothTransition.zero_of_nonpos hw.le,Complex.ofReal_zero]
    refine ⟨1,?_⟩
    filter_upwards [eventually_gt_nhds (lt_of_not_ge h)] with w hw
    rw [transition,Real.smoothTransition.one_of_one_le hw.le,Complex.ofReal_one]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_of_ne hk]
  simp

theorem gate_jet (n : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {x : E} {H : ℝ}, ContDiffAt ℝ n V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    ∀ (j : ℕ) (a : ℂ), ‖a‖ ≤ 1 → ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun z => gate (V z) j-a) x‖ ≤ B*H^n := by
  obtain ⟨B,hB,hb⟩ := transition_bound n
  refine ⟨max 2 (n.factorial*B),by simp,?_⟩
  intro E _ _ V x H hv hH hr j a ha k hk
  rcases eq_or_ne k 0 with rfl|hp
  · rw [norm_iteratedFDeriv_zero]
    have he : ‖gate (V x) j-a‖ ≤ 2 := by linarith [norm_sub_le (gate (V x) j) a,gate_bound (V x) j]
    exact he.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH)))
  rw [jet_sub_const (gate_smooth hv j) hk hp a]
  have he : ‖iteratedFDeriv ℝ k (fun z => gate (V z) j) x‖ ≤ k.factorial*B*H^k := by
    refine jet_comp (f := fun z => V z-j) (g := transition)
      (hv.sub contDiffAt_const) (transition_smooth n).contDiffAt hk ?_ (fun i hi => hb _ _ (hi.trans hk))
    intro i hi hi'
    rw [jet_sub_const hv (hi'.trans hk) (by omega)]
    exact (hr i hi (hi'.trans hk)).trans (by simpa using pow_le_pow_right₀ hH hi)
  refine he.trans (mul_le_mul ?_ (pow_le_pow_right₀ hH hk) (by positivity) (by positivity))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) (by positivity)).trans (le_max_right _ _)

end Hilbert16.Transfer.Gevrey
