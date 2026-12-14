module

public import Hilbert16.Flags.GradedJets

@[expose] public section

/-! Cost of smooth scalar operations on compact sets
and space-independent dilation of a jet. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}


namespace GradedJets
variable (h : GradedJets m A N f z)

include h
lemma compact {K : Set E} {g : E → F} (hK : IsCompact K)
    (hg : ∀ u ∈ K,ContDiffAt ℝ N g u) (ht : ∀ᶠ x in m,f x (z x) ∈ K) :
    GradedJets m A N (fun x => g ∘ f x) z := by
  let H := fun y => ∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j g y‖
  have hh : ContinuousOn H K := continuousOn_finsetSum _ fun j hj y hy =>
    ((hg y hy).continuousAt_iteratedFDeriv (by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hh
  refine h.cost (H:=fun _ => B) h.large (ht.mono fun _ hx => hg _ hx) ?_ (fun _ _ _ => ⟨B,.of_forall fun _ => le_rfl⟩)
  filter_upwards [ht] with x ht j hj
  exact (Finset.single_le_sum (f:=fun k => ‖iteratedFDeriv ℝ k g (f x (z x))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans (hB (mem_image_of_mem H ht))

lemma dilate {p : β → ℝ} (hz : ∀ᶠ x in m,1 ≤ B x)
    (hk : ∀ k,0 < k → k ≤ N → ∃ K,∀ᶠ x in m,|p x| * (A x)^k ≤ K*(B x)^k) :
    GradedJets m B N (fun x => p x • f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine (h.smooth.mono fun x hx => hx.const_smul (p x)) hz fun k hk' hN => ?_
  obtain ⟨K,hK⟩ := hk _ hk' hN
  refine ⟨C*K,?_⟩
  filter_upwards [h.smooth,hh,hK] with x hx hh hK
  rw [iteratedFDeriv_const_smul_apply (hx.of_le (by exact_mod_cast hN)),norm_smul,Real.norm_eq_abs,mul_assoc]
  calc
    _ ≤ |p x| * (C*(A x)^k) := mul_le_mul_of_nonneg_left (hh k hk' hN) (abs_nonneg _)
    _ = C*(|p x| * (A x)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (zero_le_one.trans hC)

lemma adjust_center {p : β → ℝ} (hp : ∀ᶠ x in m,1 ≤ p x) (ha : ∀ᶠ x in m,A x ≤ 8*p x^3) :
    GradedJets m (fun x => p x^4) N (fun x => p x • f x) z := by
  refine h.dilate (hp.mono fun _ hx => one_le_pow₀ hx) fun k hk _ => ⟨8^k,?_⟩
  filter_upwards [hp,ha,h.large] with x hp ha hh
  rw [abs_of_pos (zero_lt_one.trans_le hp)]
  calc
    _ ≤ p x^k*(8*p x^3)^k := mul_le_mul (le_self_pow₀ hp (by omega))
      (pow_le_pow_left₀ (by linarith) ha _) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow];congr 1;ring

lemma pair {g : β → ℂ → F} (hg : GradedJets m A N g z) :
    GradedJets m A N (fun x u => (f x u,g x u)) z := by
  let a := ContinuousLinearMap.inl ℝ E F
  let b := ContinuousLinearMap.inr ℝ E F
  refine ((h.linear a).add (hg.linear b)).congr (.of_forall fun x => .of_forall fun t => ?_)
  change (f x t,0) + (0,g x t) = _
  simp

end GradedJets
end Hilbert16.Flags

