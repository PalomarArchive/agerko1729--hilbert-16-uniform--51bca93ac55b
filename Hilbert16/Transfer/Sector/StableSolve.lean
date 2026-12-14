module

public import Hilbert16.Transfer.Sector.Stable

@[expose] public section

/-! Explicit scalar solve at every finite order. The integrand
of a given coefficient uses only lower and equal charges. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {x y v z a : ℂ} {B : ℝ}
namespace Series
variable {F H : ℕ → ℂ → ℂ} {k : ℕ}

def solution (F H : ℕ → ℂ → ℂ) (a : ℂ) (j : ℕ) := integral (integrand F H a j)

namespace Stable
variable (h : Stable F k B) (g : Stable H k B) (ha : ‖a‖ ≤ 1/8)
include h g ha

lemma ratio_cont (j : ℕ) (hj : j ≤ k) : ContinuousOn (fun z => ratio F H a z j) rim := by
  have hv (j : ℕ) (hj : j≤k) : ContinuousOn (fun z => diff F H a z j) rim := fun z hz =>
    ((h.hol j hj z (rim_size hz)).sub analyticAt_const).continuousAt.continuousWithinAt
  exact (hv j hj).div (hv 0 (Nat.zero_le _)) (fun _ hz => h.nz g ha hz)

lemma cont (j : ℕ) (hj : j ≤ k) : ContinuousOn (integrand F H a j) rim := by
  unfold integrand; split_ifs
  · exact h.initial.cont (g.initial.room ha)
  unfold coeff term
  refine continuousOn_finsetSum _ (fun b hb => continuousOn_const.mul (continuousOn_finsetProd _ ?_))
  have he := ((mem j).mp (Finset.mem_filter.mp hb).1).2
  exact fun i _ => h.ratio_cont g ha _ ((he i).2.trans hj)

variable (hb : 1 ≤ B) (hx : ‖x‖ ≤ 1) (hs : k*B*‖x‖ ≤ 1/100)
include hb hx hs

lemma pointwise (hz : z∈rim) :
    ‖trace (readings F k x) (readings H k x a) z - readings (integrand F H a) k x z‖ ≤
      size k (10*B)*‖x‖^(k+1) := by
  have ht := h.bounded g ha hb hz
  have hu : (k:ℝ)*(10*B)*‖x‖ ≤ 1/2 := by linarith
  have hd : ‖diff F H a z 0/z-1‖<1 := (h.initial.near (g.initial.room ha) hz).trans_lt (by norm_num)
  have hv : ‖1+positive (ratio F H a z) k x-1‖<1 := by
    rw [add_sub_cancel_left]; exact ((positive_le ht hx).trans hu).trans_lt (by norm_num)
  rw [terms_eq,trace,expansion (h.nz g ha hz),log_product hd hv]
  change ‖trace (F 0) (H 0 a) z+_- (trace (F 0) (H 0 a) z + _)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact approximate ht (by linarith) hx hu

theorem solve_error : ‖solve (readings F k x) (readings H k x a)-eval (solution F H a) k x‖ ≤
    (1/2)*size k (10*B)*‖x‖^(k+1) := by
  have hi (j : ℕ) (hj : j∈Finset.range (k+1)) : ContinuousOn (fun z => x^j*integrand F H a j z) rim :=
    continuousOn_const.mul (h.cont g ha j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hv : ContinuousOn (readings (integrand F H a) k x) rim := continuousOn_finsetSum _ hi
  have he : integral (readings (integrand F H a) k x) = eval (solution F H a) k x := by
    unfold readings eval solution
    rw [sum _ hi]; simp only [mul]
  rw [solve,← he,← sub ((h.near hx hs).cont ((g.near hx hs).room ha)) hv,mul_assoc]
  exact LogCircle.bound (fun _ hz => h.pointwise g ha hb hx hs hz)

theorem recovery (hv : ‖v‖ ≤ 1/8) :
    ‖v-eval (solution F H a) k x‖ ≤
      2*‖readings F k x v-readings H k x a‖ + (1/2)*size k (10*B)*‖x‖^(k+1) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (solve (readings F k x) (readings H k x a)) _).trans
    (add_le_add ((h.near hx hs).recovery hv ((g.near hx hs).room ha)) (h.solve_error g ha hb hx hs))

end Stable
end Series
end Hilbert16.Transfer.Sector.LogCircle
