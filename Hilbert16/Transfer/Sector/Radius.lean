module

public import Hilbert16.Transfer.Sector.Euler
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Through the last nonnegative power the terms in the
comparison decrease geometrically. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


lemma pow_step {i : ℕ} (h : (i:ℝ) ≤ a) : (a+1)^i ≤ 3*a^i := by
  by_cases hi : i=0
  · norm_num [hi]
  have hp := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)).trans_le h
  have hu : a+1 ≤ Real.exp a⁻¹*a := by
    have hs := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a⁻¹) hp.le
    rw [add_mul,inv_mul_cancel₀ hp.ne',one_mul,add_comm] at hs
    exact hs
  refine (pow_le_pow_left₀ (by linarith) hu _).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le) (by positivity)
  rwa [← div_eq_mul_inv,div_le_one hp]

namespace Profile
variable (D)

lemma increase (hC : 0 ≤ C) (i : ℕ) :
    D.budget C (i+1) ≤ 3*(C*(D.size+i+1))*D.budget C i := by
  have hu := D.size_pos
  have hh := pow_step (show (i:ℝ) ≤ D.size+i by linarith)
  rw [budget,budget,Nat.cast_succ,← add_assoc,pow_succ',mul_pow,mul_pow]
  calc
    _ ≤ C*(D.size+i+1)*(C^i*(3*(D.size+i)^i)) := by gcongr
    _ = _ := by ring

lemma geometric (hC : 0 < C) (hk : 48*C ≤ k) (hf : D.fast=0) {i : ℕ}
    (hi : i < stop D.exp) (hr : k*(D.high+1) ≤ r) :
    D.cost k C (i+1) r ≤ D.cost k C i r/2 := by
  have ha := D.hpos
  have hK : 0 < k := by linarith
  have hh : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hv : D.size+i+1 ≤ 4*(D.high+1) := by
    have ht := (lt_stop _ _).mp hi
    unfold exp size at *
    linarith
  have hd (i) := D.budget_nonneg hC.le i
  have hu := D.weight_pos k r
  have hs : 3*(C*(D.size+i+1))*(2/r) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left hv hC.le,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ D.high+1),hr]
  calc
    _ ≤ D.weight k r * (3*(C*(D.size+i+1))*D.budget C i)*(2/r)^(i+1) := by
      unfold cost
      gcongr
      exact D.increase hC.le i
    _ = D.cost k C i r * (3*(C*(D.size+i+1))*(2/r)) := by unfold cost; rw [pow_succ]; ring
    _ ≤ _ := by rw [div_eq_mul_one_div (D.cost k C i r)]; exact mul_le_mul_of_nonneg_left hs (D.cost_nonneg hC.le hh.le k i)

lemma plateau (hf : D.fast=0) (hk : 0 < k) (hr : 0 < r) (hs : r ≤ s) (hu : s ≤ k*(D.high+2)) :
    D.weight k s ≤ Real.exp 2 * D.weight k r := by
  have hp := hr.trans_le hs
  have hh := D.shift_pos k hr
  have hv := D.shift_pos k hp
  have ha : D.shift k s ≤ D.shift k r + 2*k := by
    have hi := le_max_right r (k*D.high)
    unfold shift
    apply max_le <;> linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hv hh)
  rw [Real.log_div hv.ne' hh.ne',← div_self hh.ne',← sub_div] at ht
  have hl : D.high*((D.shift k s-D.shift k r)/D.shift k r) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hh]
    have hi : k*D.high ≤ D.shift k r := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left ha D.hpos,hi]
  have he : Real.log (2/s) ≤ Real.log (2/r) := Real.log_le_log (by positivity) (by gcongr)
  rw [weight,weight,← Real.exp_add,Real.exp_le_exp,heat,heat,hf,zero_mul,zero_mul,
    Real.log_mul (by norm_num) hv.ne',Real.log_mul (by norm_num) hh.ne']
  linarith only [mul_le_mul_of_nonneg_left ht D.hpos,hl,mul_le_mul_of_nonneg_left he D.lpos]

end Profile
end Hilbert16.Transfer.Sector

