module

public import Hilbert16.Flags.TrialMargin

@[expose] public section

/-! Uniform convergence in the full test strip when all the
finite target jets and their displacement vanish. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Gaussian.Adjusted
variable {β : Type} {m : Filter β} {n : ℕ} {P : β → Adjusted n} {b c C : ℝ}

structure Shrinking (P : β → Adjusted n) (b c C : ℝ) (m : Filter β) : Prop where
  fast : 1 ≤ c
  fixed : ∀ᶠ x in m,(P x).jetRate = c ∧ (P x).valueRate ∈ Ioc 0 1 ∧ (P x).limit = b
  accurate : ∀ᶠ x in m,(P x).precise C
  height : Tendsto (fun x => (P x).height) m (𝓝 0)
  value : Tendsto (fun x => (P x).offset) m (𝓝 0)
  jets : Tendsto (fun x => (P x).jets) m (𝓝 0)

namespace Shrinking
variable (h : Shrinking P b c C m)
include h

lemma bounded : ∀ᶠ x in m,(P x).Bounded c (|b|+1) C := by
  have hs := h.height.abs.const_mul c
  simp only [abs_zero,mul_zero] at hs
  have he : 0 < |b|+1 := by positivity
  have ht := h.value.abs
  have hu := h.jets.norm
  rw [abs_zero] at ht
  rw [norm_zero] at hu
  filter_upwards [h.fixed,h.accurate,hs.eventually_le_const one_pos,ht.eventually_le_const he,hu.eventually_le_const he] with x hx ha hd ht hu
  exact ⟨ha,hx.1,h.fast,hx.2.1,by rw [hx.2.2]; exact le_add_of_nonneg_right zero_le_one,ht,hu,hd⟩

lemma travel : Tendsto (fun x => (P x).toData.cost) m (𝓝 0) := by
  have ht := (h.jets.norm.add h.value.abs).div_const c
  simp only [norm_zero,abs_zero,add_zero,zero_div] at ht
  refine squeeze_zero' (h.bounded.mono fun _ hx => Data.cost_nonneg (hx.fixed.symm ▸ hx.fast) hx.slow.1.le) ?_ ht
  filter_upwards [h.bounded] with x hx
  rw [Data.cost,hx.fixed,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hx.slow.2) _) hx.positive.le

theorem tube (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → ‖(P x).line k z - (if k = 0 then (b:ℂ) else 0)‖ < ε := by
  obtain ⟨M,hM,hm⟩ := Data.jet_bound (n+2) k c
  obtain ⟨K,hK,hk⟩ := bound_change n c (|b|+1) C
  obtain ⟨N,hN,hn⟩ := amend_bound k (n+1) 1
  have ht := ((h.value.abs.add (h.travel.mul_const (c^k))).mul_const M).add ((h.height.abs.const_mul K).mul_const N)
  simp only [abs_zero,mul_zero,zero_mul,add_zero] at ht
  filter_upwards [h.fixed,h.bounded,ht.eventually_lt_const he] with x hx hd ht z hz
  let Q := P x
  have hp : Q.jetRate * |z.im| ≤ c := by rw [hd.fixed];exact mul_le_of_le_one_right hd.positive.le hz
  have hv := hm Q.toData z (hd.fixed.symm ▸ hd.fast) hd.rates hp
  have h₁ : ‖Q.toData.path k z - Q.toData.base k‖ ≤ (|Q.offset| + Q.toData.cost * c^k)*M := by
    refine hv.trans ?_
    rw [hd.fixed]
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hd.slow.1.le hd.slow.2)) _) hM
  have h₂ := (hn Q.center Q.change z hz).trans (mul_le_mul_of_nonneg_right (hk Q hd) hN)
  rw [← hx.2.2]
  change ‖Q.line k z - Q.toData.base k‖ < ε
  rw [line,Pi.add_apply,add_sub_right_comm]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_lt ht

end Shrinking
end Hilbert16.Flags.Gaussian.Adjusted
