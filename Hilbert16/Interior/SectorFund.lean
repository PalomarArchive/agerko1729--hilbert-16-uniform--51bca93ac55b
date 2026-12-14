module

public import Hilbert16.Interior.SectorGeometric

@[expose] public section

/-! # Charge tails and analytic coefficients on the full amplitude disc -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.Row
open Gevrey
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {b s u : ℝ}
    (H : Row J b s) {e : Bool} {z x : ℂ} {y : Y} {n : ℕ}

def piece (e : Bool) (x z : ℂ) (y : Y) (n : ℕ) := x^n * H.fn e n (z,y)
def tile (j n : ℕ) (p : ℂ × Y) := p.1^n * H.jet n j p.2
def column (j : ℕ) (p : ℂ × Y) := ∑' n,H.tile j n p

theorem tile_bound (hx : ‖x‖ ≤ 8) (hy : y ∈ J) (j n : ℕ) :
    ‖H.tile j n (x,y)‖ ≤ major H.B H.A j * decay n := by
  have hp := H.pos
  have ha : 0 < H.A := zero_lt_one.trans_le H.large
  rw [tile,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (H.coeff n j y hy)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold major decay
  rw [show (1/2:ℝ) = 8*(1/16) by norm_num,mul_pow]
  ring

theorem column_bound (hx : ‖x‖ ≤ 8) (hy : y ∈ J) (j : ℕ) :
    ‖H.column j (x,y)‖ ≤ major (2*H.B) H.A j := by
  have hb := sums_decay.mul_left (major H.B H.A j)
  have hh := hb.summable.of_norm_bounded (H.tile_bound hx hy j)
  exact (hh.hasSum.norm_le_of_bounded hb (H.tile_bound hx hy j)).trans_eq (by unfold major; ring)

theorem column_hol (ho : IsOpen J) (j : ℕ) :
    AnalyticOnNhd ℂ (H.column j) (ball 0 8 ×ˢ J) := by
  refine AnalyticSeries.on_open (isOpen_ball.prod ho) (sums_decay.summable.mul_left (major H.B H.A j))
    (fun n x hx => (analyticAt_fst.fun_pow _).mul ((H.analytic n j _ hx.2).comp analyticAt_snd)) ?_
  exact fun n p hp => H.tile_bound (mem_ball_zero_iff.mp hp.1).le hp.2 j n

theorem column_zero (j : ℕ) (y : Y) : H.column j (0,y) = H.jet 0 j y := by
  rw [column,tsum_eq_single 0 (by intro n hn; simp [tile,hn])]
  simp [tile]

variable (h : Envelope s u z x) (hz : z ∈ (half e b).region) (hy : y ∈ J)
include h hz hy

theorem piece_bound (n : ℕ) (hn : (n:ℝ)<u) : ‖H.piece e x z y n‖ ≤ H.B*decay n := by
  rw [piece,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (H.bound _ _ hz hy) (by positivity)).trans ?_
  unfold decay
  linarith only [mul_le_mul_of_nonneg_left (h.weighted hn) H.pos.le]

theorem read_bound : ‖H.read e u z x y‖ ≤ 2*H.B := geom_cut (H.piece_bound h hz hy) H.pos.le

theorem suffix (k : ℕ) (hk : (k:ℝ) ≤ u) (hs : s ≤ 1) (he : 1 ≤ ‖z‖) :
    ‖H.read e u z x y - sum (H.piece e x z y) k‖ ≤ (H.B*∑' n,prices k n)*‖x‖^k := by
  have hd i (hi : k ≤ i) (hu : i < ⌈u⌉₊) : ‖enabled u (H.piece e x z y) i‖ ≤ H.B*‖x‖^k * prices k i := by
    refine (enabled_bound _ _ _).trans ?_
    rw [piece,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (H.bound _ _ hz hy) (by positivity)).trans ?_
    unfold prices decay
    linarith only [mul_le_mul_of_nonneg_left (h.suffixed (Nat.lt_ceil.mp hu) hi hs he) H.pos.le]
  change ‖truncate u (H.piece e x z y) - sum _ _‖ ≤ _
  rw [truncate,← prefix_eq (a:=H.piece e x z y) hk,sum,sum,← Finset.sum_Ico_eq_sub _ (Nat.cast_le.mp (hk.trans (Nat.le_ceil u)))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => hd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).trans ?_)
  rw [← Finset.mul_sum,mul_right_comm H.B (∑' n,prices k n)]
  exact mul_le_mul_of_nonneg_left ((prices_sum k).sum_le_tsum _ (by intros; unfold prices decay; positivity))
    (mul_nonneg H.pos.le (by positivity))

end Hilbert16.Transfer.Sector.Row

