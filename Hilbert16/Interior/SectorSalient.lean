module

public import Hilbert16.Transfer.Sector.Rows
public import Hilbert16.Transfer.Gevrey.Order

@[expose] public section

/-! # Effective slow amplitudes in a truncated lateral row -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector
variable {s u : ℝ} {x z : ℂ} {n : ℕ}

def spread (s : ℝ) (n : ℕ) (z : ℂ) := Real.exp (s*Real.log (max 1 (n/‖z‖)))

theorem spreading (s n z) : growth s n z = spread s n z ^ n := by
  rw [growth,spread,← Real.exp_nat_mul]
  congr 1
  ring

theorem spread_bound (hs : s ≤ 1) (hz : 1 ≤ ‖z‖) : spread s n z ≤ 1+n := by
  have hh := le_max_left 1 ((n:ℝ)/‖z‖)
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg hh) hs)
  rw [Real.exp_log (zero_lt_one.trans_le hh)] at he
  exact he.trans (max_le (by simp) ((div_le_self (by positivity) hz).trans (by linarith)))

structure Envelope (s u : ℝ) (z x : ℂ) : Prop where
  small : ‖x‖ ≤ 8
  growth : ∀ n : ℕ,(n:ℝ) < u → ‖x‖*spread s n z ≤ 8

namespace Envelope
theorem outer (hs : s ≤ 1) (hz : 0 < ‖z‖) (hu : u ≤ 8*‖z‖) : Envelope s u z 1 := by
  refine ⟨by simp,fun n hn => ?_⟩
  rw [norm_one,one_mul,spread]
  have hh := le_max_left 1 ((n:ℝ)/‖z‖)
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg hh) hs)
  rw [Real.exp_log (zero_lt_one.trans_le hh)] at he
  exact he.trans (max_le (by norm_num) ((div_le_iff₀ hz).mpr (hn.le.trans hu)))

theorem inner (hs : 0 ≤ s) (hz : 0 < ‖z‖) (hu : 0 < u) (hx : ‖x‖ ≤ 8)
    (hw : ‖x‖ ≤ 8*Real.exp (s*(Real.log ‖z‖-Real.log u))) : Envelope s u z x := by
  refine ⟨hx,fun n hn => ?_⟩
  rcases le_total ((n:ℝ)/‖z‖) 1 with h|h
  · simpa [spread,max_eq_left h] using hx
  unfold spread
  rw [max_eq_right h]
  have he := Real.log_le_log (zero_lt_one.trans_le h) (div_le_div_of_nonneg_right hn.le hz.le)
  rw [Real.log_div hu.ne' hz.ne'] at he
  refine (mul_le_mul hw (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hs)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,← mul_add]
  simp

theorem weighted (h : Envelope s u z x) (hn : (n:ℝ) < u) :
    ‖x‖^n*((1/16:ℝ)^n * Sector.growth s n z) ≤ (1/2:ℝ)^n := by
  rw [spreading,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by unfold spread; positivity)
  linarith [h.growth n hn]

theorem suffixed (h : Envelope s u z x) (hn : (n:ℝ) < u) {k : ℕ} (hk : k ≤ n)
    (hs : s ≤ 1) (hz : 1 ≤ ‖z‖) :
    ‖x‖^n*((1/16:ℝ)^n * Sector.growth s n z) ≤ ‖x‖^k * ((1+(n:ℝ))^k * (1/2:ℝ)^n) := by
  let a := spread s n z
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : a ≤ 1+(n:ℝ) := spread_bound hs hz
  have hh : ‖x‖*a ≤ 8 := h.growth n hn
  have ht : (‖x‖*a)^n ≤ (‖x‖*(1+n))^k * (8:ℝ)^n := by
    nth_rewrite 1 [← Nat.add_sub_of_le hk]
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) _)
      ((pow_le_pow_left₀ (by positivity) hh _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)))
      (by positivity) (by positivity)
  rw [spreading,show (1/2:ℝ) = 8*(1/16) by norm_num,mul_pow]
  simp only [mul_pow] at ht
  dsimp only [a] at ht
  nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/16:ℝ)^n)]

end Envelope
end Hilbert16.Transfer.Sector

