module

public import Hilbert16.Transfer.Release.Upper

@[expose] public section

/-! Uniform Gevrey columns for the packet and each degree
of the slow exponential. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h

open Relative Metric Gevrey
variable {e : ℝ} (he : F.Reach e)
include he

def jetColumn (i m j : ℕ) : Column J (h.jet (h.count i) i m j) where
  C := h.total (h.count i) e
  K := h.speed e
  base := (h.speed_pos he).le
  pref := h.total_pos _ _
  hol k := h.jet_hol he (h.count_covers i) m j k
  bound k _ hy := h.jet_bound he (h.count_covers i) hy m j k

def packetColumn (i m : ℕ) : Column (ball 0 (1/2) ×ˢ J) (h.jetPacket (h.count i) i m) where
  C := 4*h.total (h.count i) e
  K := h.speed e
  base := (h.speed_pos he).le
  pref := mul_nonneg (by norm_num) (h.total_pos _ _)
  hol k := h.jetPacket_hol he (h.count_covers i) m k
  bound k _ hy := (h.jetPacket_bound he (h.count_covers i) hy.2 (mem_ball_zero_iff.mp hy.1).le m k).trans
    (major_mono (mul_nonneg zero_le_two (h.total_pos _ _)) (h.speed_pos he).le (by linarith [h.total_pos (h.count i) e]) le_rfl _)

variable {D : ℂ} (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2)
include hy hD

lemma approx_sum (v : ℝ) (i m : ℕ) :
    HasSum (fun j => approx v (h.jet (h.count i) i m j) (c,y)*D^j)
      (approx v (h.jetPacket (h.count i) i m) (c,(D,y))) := by
  have ha := hasSum_sum (s := Finset.range ⌈v⌉₊) fun k _ =>
    ((h.jetPacket_sum he (h.count_covers i) hy hD m k).mul_right (c^k)).mul_left (gate v k)
  simp only [approx,Gevrey.truncate,Gevrey.sum,enabled,jets,Finset.sum_mul]
  simpa only [jetEntry,mul_assoc,mul_comm,mul_left_comm] using ha

variable {X : ℝ} (hc : ‖c‖*X ≤ B) (hx : Order (h.speed e*B) δ X)
include hc hx

lemma approx_tail (i m N : ℕ) :
    ‖approx (δ*X) (h.jetPacket (h.count i) i m) (c,(D,y)) -
      ∑ j ∈ Finset.range N,approx (δ*X) (h.jet (h.count i) i m j) (c,y)*D^j‖ ≤
      4*h.total (h.count i) e*‖D‖^N := by
  let f := fun j => approx (δ*X) (h.jet (h.count i) i m j) (c,y)*D^j
  have hf := h.approx_sum (c := c) he hy hD (δ*X) i m
  have hC := h.total_pos (h.count i) e
  rw [← hf.tsum_eq,← hf.summable.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hu (j : ℕ) : ‖f (j+N)‖ ≤ (2*h.total (h.count i) e*‖D‖^N)*(1/2:ℝ)^j := by
    let Z := h.jetColumn he i m (j+N)
    have hh : ‖approx (δ*X) (h.jet (h.count i) i m (j+N)) (c,y)‖ ≤ 2*h.total (h.count i) e :=
      hx.bounded hC (fun k _ => Z.bound_at hc hy hx.size k)
    unfold f
    rw [norm_mul,norm_pow,pow_add,mul_comm (‖D‖^j),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hh (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hD _) (by positivity) (by positivity)
  have ht := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hb := ((summable_nat_add_iff N).mpr hf.summable).hasSum.norm_le_of_bounded (ht.mul_left _) hu
  exact hb.trans_eq (by ring)

end Small
end Family
end Hilbert16.Transfer.Cluster
