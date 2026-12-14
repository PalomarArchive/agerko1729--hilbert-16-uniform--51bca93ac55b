module

public import Hilbert16.Interior.SectorFund
public import Hilbert16.Transfer.Relative.Approx

@[expose] public section

/-! # Reordering charge truncation and inverse-power truncation -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector
open Gevrey

theorem cutoff_sum (u) (g : ℕ → ℕ → ℂ) (j) :
    truncate u (fun n => sum (g n) j) = sum (fun k => truncate u (fun n => g n k)) j := by
  simp only [truncate,sum,enabled,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cutoff_sub (u) (g h : ℕ → ℂ) :
    truncate u g - truncate u h = truncate u (fun n => g n-h n) := by
  simp only [truncate,sum,enabled,mul_sub,Finset.sum_sub_distrib]

namespace Row
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {b s u : ℝ}
    (H : Row J b s) {e : Bool} {z x : ℂ} {y : Y} {j n m : ℕ}

def data (ho : IsOpen J) : Relative.Column (ball 0 8 ×ˢ J) H.column where
  C := 2*H.B
  K := H.A
  base := zero_le_one.trans H.large
  pref := mul_nonneg zero_le_two H.pos.le
  hol := H.column_hol ho
  bound j _ hy := H.column_bound (mem_ball_zero_iff.mp hy.1).le hy.2 j

def item (x z : ℂ) (y : Y) (n j : ℕ) := H.tile j n (x,y)*z⁻¹^j

theorem item_bound (hx : ‖x‖ ≤ 8) (hy : y ∈ J) (j n : ℕ) :
    ‖H.item x z y n j‖ ≤ major H.B (H.A/‖z‖) j * decay n := by
  rw [item,norm_mul,norm_pow,norm_inv]
  refine (mul_le_mul_of_nonneg_right (H.tile_bound hx hy j n) (by positivity)).trans_eq ?_
  unfold major; rw [div_eq_mul_inv,mul_pow]; ring

theorem item_cut (hx : ‖x‖ ≤ 8) (hy : y ∈ J) (hm : (m:ℝ) ≤ u) (j : ℕ) :
    ‖truncate u (fun n => H.item x z y n j)-H.column j (x,y)*z⁻¹^j‖ ≤
      major (4*H.B*decay m) (H.A/‖z‖) j := by
  have ha : 0 ≤ H.A/‖z‖ := div_nonneg (zero_le_one.trans H.large) (norm_nonneg _)
  have ht := geom_error (H.item_bound (z:=z) hx hy j) (major_nonneg H.pos.le ha j) hm
  simp only [item,tsum_mul_right] at ht
  exact ht.trans_eq (by unfold major; ring)

theorem item_error (h : Envelope s u z x) (hz : z ∈ (half e b).region) (hy : y ∈ J)
    (j : ℕ) (n : ℕ) (hn : (n:ℝ) < u) :
    ‖H.piece e x z y n - sum (H.item x z y n) j‖ ≤ major H.B (H.A/‖z‖) j * decay n := by
  have he : sum (H.item x z y n) j = x^n*sum (fun i => H.jet n i y*z⁻¹^i) j := by
    simp only [sum,item,tile,Finset.mul_sum,mul_assoc]
  rw [he,piece,← mul_sub,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (H.error e n j z hz y hy) (by positivity)).trans ?_
  have hp := major_nonneg H.pos.le (div_nonneg (zero_le_one.trans H.large) (norm_nonneg z)) j
  have hk := mul_le_mul_of_nonneg_left (h.weighted hn) hp
  unfold major at hk ⊢
  unfold decay
  linarith only [hk]

theorem inverse_error (h : Envelope s u z x) (hz : z ∈ (half e b).region) (hy : y ∈ J)
    (hm : (m:ℝ) ≤ u) (hj : H.A/‖z‖*j ≤ 1/2) :
    ‖H.read e u z x y-sum (fun i => H.column i (x,y)*z⁻¹^i) j‖ ≤
      2*major H.B (H.A/‖z‖) j + 8*H.B*decay m := by
  let w := truncate u (fun n => sum (H.item x z y n) j)
  have ha := div_nonneg (zero_le_one.trans H.large) (norm_nonneg z)
  have hh : ‖H.read e u z x y-w‖ ≤ 2*major H.B (H.A/‖z‖) j := by
    change ‖truncate u (H.piece e x z y)-truncate u _‖ ≤ _
    rw [cutoff_sub]
    exact geom_cut (H.item_error h hz hy j) (major_nonneg H.pos.le ha j)
  have hb : 0 ≤ 4*H.B*decay m := by have := H.pos; unfold decay; positivity
  have he := Gevrey.tail hb ha (Nat.zero_le j) hj (fun i _ _ => H.item_cut (z:=z) h.small hy hm i)
  simp only [sum_zero,sub_zero,major,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at he
  have ht : ‖w - sum (fun i => H.column i (x,y)*z⁻¹^i) j‖ ≤ 8*H.B*decay m := by
    unfold w
    rw [cutoff_sum,sum,sum,← Finset.sum_sub_distrib]
    exact he.trans_eq (by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add hh ht)

end Row
end Hilbert16.Transfer.Sector
