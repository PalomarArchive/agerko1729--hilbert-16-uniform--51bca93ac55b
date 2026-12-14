module

public import Hilbert16.Transfer.Rapid.Packet

@[expose] public section

/-! With a reserve in the slow exponential, the optimum
rectangle for a requested fast degree has height comparable
to the ratio of real clocks. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

def full (i : ℕ) (c z : ℂ) (y : Y) :=
  ∑ a ∈ Finset.range (i+1),expMode a (c*z)*P.packet a (P.phase c z y)

structure Reserve (_P : Scheme F ω) (δ : ℝ) (i : ℕ) (c z : ℂ) : Prop where
  regular : Region δ c
  size : 1 < ‖z‖
  small : Real.exp (-ω*z.re/2) < 1/2
  price : rate ω δ i ≤ Real.exp (ω*z.re/16)
  gain : 3*rate ω δ i*‖Rapid.amp ω z‖ ≤ Real.exp (-ω*z.re/2)

variable {P} (h : P.Reserve δ i c z) (hy : y ∈ J)
include h hy

lemma Reserve.mem : P.phase c z y ∈ P.Domain δ i := by
  refine ⟨?_,?_,h.gain.trans_lt h.small,hy⟩
  · simpa [phase] using h.regular
  simp only [phase,amps,norm_inv]
  exact inv_lt_one_of_one_lt₀ h.size

lemma Reserve.tail (hn : n ≤ i) (j : ℕ) :
    ‖P.packet n (P.phase c z y)-∑ k ∈ Finset.range j,P.entry n k (P.phase c z y)‖ ≤
      2*(∑' w,F.B.weightOf w)*Real.exp (ω*z.re/16-j*(ω*z.re)/2) := by
  have hh := P.powers (h.mem hy) hn
  have hb : 0 ≤ ∑' w,F.B.weightOf w := tsum_nonneg F.B.wpos
  refine (hh.tail j).trans ?_
  calc
    _ ≤ 2*(Real.exp (ω*z.re/16)*∑' w,F.B.weightOf w)*Real.exp (-ω*z.re/2)^j := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.price hb) zero_le_two)
        (pow_le_pow_left₀ hh.pos h.gain j) (pow_nonneg hh.pos _) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,show ω*z.re/16-j*(ω*z.re)/2=ω*z.re/16+j*(-ω*z.re/2) by ring,Real.exp_add]; ring

theorem Reserve.extraction (hz : Zone F.A T c z) (hi : ω*z.re ≤ i*(c*z).re) :
    ‖F.endpt ((c,z),y)-P.full i c z y‖ ≤
      (1+2*((i:ℝ)+1))*(∑' w,F.B.weightOf w)*Real.exp (-(i*(c*z).re)/4) := by
  let a := ω*z.re
  let d := i*(c*z).re
  let j := ⌈d/a⌉₊
  let M := ∑' w,F.B.weightOf w
  let X := M*Real.exp (-d/4)
  have hp : 0 < a := mul_pos P.pos (hz.1.trans hz.2.2.1)
  change a ≤ d at hi
  have hm : 0 ≤ M := tsum_nonneg F.B.wpos
  have h₀ : d ≤ (j:ℝ)*a := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₁ : (j:ℝ)*a ≤ d+a := by
    have hh := Nat.ceil_lt_add_one (div_nonneg (hp.le.trans hi) hp.le)
    change (j:ℝ) < d/a+1 at hh
    have hh := mul_le_mul_of_nonneg_right hh.le hp.le
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  have hf := P.finite_error hz h.regular hy le_rfl (show d ≤ ω*j*z.re by rw [mul_comm ω,mul_assoc]; exact h₀)
  have hu : ‖F.endpt ((c,z),y)-F.keep (indices ω i j) ((c,z),y)‖ ≤ X := by
    refine hf.trans ?_
    have hg := rate_one P.pos h.regular.pos h.regular.short i
    rw [mul_comm _ M,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hg) h.price _) (Real.exp_pos _).le).trans ?_) hm
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
    change ((j:ℝ)+1)*(a/16)+(-d/2) ≤ -d/4
    linarith
  have hv : ‖P.full i c z y-F.keep (indices ω i j) ((c,z),y)‖ ≤ (i+1)*(2*X) := by
    have he : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.size)
    rw [full,P.read he,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [show (i+1:ℝ)*(2*X)=∑ _n ∈ Finset.range (i+1), 2*X by simp]
    refine Finset.sum_le_sum fun n hn => ?_
    have hw : ‖expMode n (c*z)‖ ≤ 1 := by
      rw [expMode,Complex.norm_exp,Real.exp_le_one_iff]
      simpa [Complex.mul_re] using neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hz.2.2.2.1.le)
    rw [← mul_sub,norm_mul]
    refine ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (h.tail hy (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) _)).trans ?_
    unfold X
    rw [← mul_assoc 2 M]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [Nat.cast_add,Nat.cast_one]
    change a/16-((j:ℝ)+1)*a/2 ≤ -d/4
    linarith
  rw [← sub_sub_sub_cancel_right _ _ (F.keep (indices ω i j) ((c,z),y))]
  exact ((norm_sub_le _ _).trans (add_le_add hu hv)).trans_eq (by unfold X M d; ring)

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster
