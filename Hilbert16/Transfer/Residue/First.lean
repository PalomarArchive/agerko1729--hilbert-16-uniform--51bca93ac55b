module

public import Hilbert16.Transfer.Residue.Front

@[expose] public section

/-! The leading slow series has a geometric majorant,
with no loss depending on the approach to the real slope. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h

lemma front_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J) (j n : ℕ) :
    ‖h.piece 0 0 j (c,y)‖ ≤ (∑' w,F.B.weightOf w)*Real.exp (R.ω*h.price n δ c)^j := by
  have hp := F.B.pos
  have hw := R.pos
  let a := R.charge 0 j
  let q := 2*‖c‖/F.A*(R.ω*j)
  let m := ⌊q⌋₊
  have hq : 0 ≤ q := by unfold q; positivity
  have he : a.1=0 := by simp [a,Grid.charge]
  have ht : ‖value a c‖ ≤ F.A*((m:ℝ)+1)/2 := by
    have hu : q < (m:ℝ)+1 := Nat.lt_floor_add_one q
    unfold q at hu
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at hu
    have hk := (hc.shape (show a ∈ R.S from ⟨_,_,rfl⟩)).2
    rw [he,show R.shift a = R.ω*j from R.shift_charge _ _] at hk
    linarith
  let B := h.scale n δ
  have hB : 1 ≤ B := h.scale_one
  let G := Grid.limited hp m B hB
  have hh (w : List I) : G.Enough a c (L.costs w) :=
    hc.guard_zero hp hd hv h.rates h.fast w he ht hB (le_max_left _ _)
  have hg : G.constant ≤ Real.exp (R.ω*h.price n δ c)^j := by
    rw [show G.constant=B^m from Grid.limited_value _ _ _ _,← Real.exp_log (zero_lt_one.trans_le hB),
      ← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    change (m:ℝ)*Real.log B ≤ (j:ℝ)*(R.ω*(2*‖c‖/F.A*Real.log B))
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le hq) (Real.log_nonneg hB)).trans_eq (by unfold q; ring)
  have hb (w : List I) : ‖F.poleTerm (a,0) w (c,y)‖ ≤ G.constant*F.B.weightOf w := by
    simpa [poleTerm] using F.scale G hy w (by positivity) ((hh w).project 0).2
  have hf := (F.B.summable.mul_left _).of_norm_bounded hb
  have hb' := hf.hasSum.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hb
  simp only [piece,Nat.factorial_zero,Nat.cast_one,div_one]
  exact hb'.trans ((mul_le_mul_of_nonneg_right hg (tsum_nonneg F.B.wpos)).trans_eq (mul_comm _ _))

variable {h} {w : ℂ} (hr : h.Reserve n δ c w)
include hr

lemma Reserve.front (hy : y ∈ J) :
    ‖h.packet 0 0 ((c,h.damping w),y) - F.pole (0,0) (c,y)‖ ≤
      2*(∑' q,F.B.weightOf q)*Real.exp (-R.ω*w.re/2) := by
  let K := ∑' q,F.B.weightOf q
  let d := h.ratio n δ (c,h.damping w)
  have hd : 0 ≤ d := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hk : 0 ≤ K := tsum_nonneg F.B.wpos
  let x := ((c,h.damping w),y)
  have he (j : ℕ) : ‖h.entry 0 0 j x‖ ≤ K*d^j := by
    rw [entry,norm_mul,norm_pow,show d = Real.exp (R.ω*h.price n δ c)*‖h.damping w‖ from rfl,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.front_bound hr.good hr.pos hr.angle.le hy j n) (by positivity)
  have ht := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := (ht.summable.mul_left K).of_norm_bounded fun j => (he j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hr.mem.2.2.le j) hk)
  have hv : h.entry 0 0 0 x = F.pole (0,0) (c,y) := by simp [entry,piece,x,Grid.charge,Prod.mk_zero_zero]
  change ‖h.packet 0 0 x-_‖ ≤ _
  rw [packet,← hu.sum_add_tsum_nat_add 1,Finset.sum_range_one,hv,add_sub_cancel_left]
  have hb (j : ℕ) : ‖h.entry 0 0 (j+1) x‖ ≤ (K*d)*(1/2:ℝ)^j := by
    refine (he _).trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hr.mem.2.2.le j) (mul_nonneg hk hd)
  have hs := ((summable_nat_add_iff 1).mpr hu).hasSum.norm_le_of_bounded (ht.mul_left _) hb
  refine hs.trans ?_
  change K*d*(1-1/2)⁻¹ ≤ 2*K*_
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left (show d ≤ _ from hr.bound) hk]

end Small
end Family
end Hilbert16.Transfer.Cluster
