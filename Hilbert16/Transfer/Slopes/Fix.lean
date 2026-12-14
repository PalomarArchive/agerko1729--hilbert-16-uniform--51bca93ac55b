module

public import Hilbert16.Transfer.Slopes.Price
public import Hilbert16.Transfer.Slow.Taylor

@[expose] public section

/-! For a fixed slow pole, all jet orders can use the same
Cauchy disk. Its bounds are polynomial in the inverse width. -/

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

def count (_h : F.Small R) (i : ℕ) := ⌈4*(R.ω*i)/F.A⌉₊

lemma count_ok (i : ℕ) : 4*(R.ω*i) ≤ F.A*(h.count i+1) := by
  have hi : 4*(R.ω*i)/F.A ≤ h.count i := Nat.le_ceil _
  rw [div_le_iff₀ F.B.pos] at hi
  linarith [F.B.pos]

def budgetPole (i j : ℕ) (δ : ℝ) := h.factor (h.count i) δ * h.scale (h.count i) δ ^ h.count j

lemma piece_hol (hc : R.Good c) (hd : c.im ≠ 0) (hy : y ∈ J) (i m j : ℕ) :
    AnalyticAt ℂ (h.piece i m j) (c,y) :=
  (h.analytic (s := (R.charge i j,m)) hc hd ⟨_,_,rfl⟩ hy).div_const

lemma fixed_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J) (i m j : ℕ) :
    ‖h.piece i m j (c,y)‖ ≤ h.budgetPole i j δ := by
  refine (h.piece_bound hc hd hv hy (h.count_ok i) m j).trans (mul_le_mul_of_nonneg_left ?_ h.factor_pos)
  let B := h.scale (h.count i) δ
  have hb : 1 ≤ B := h.scale_one
  have hp : 0 ≤ R.ω*j := mul_nonneg R.pos.le (Nat.cast_nonneg _)
  have hq : 2*‖c‖*(R.ω*j)/F.A ≤ h.count j :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hc.one] : 2*‖c‖ ≤ 4) hp) F.B.pos.le).trans
      (Nat.le_ceil _)
  change Real.exp (R.ω*h.price (h.count i) δ c)^j ≤ B^h.count j
  rw [← Real.exp_log (zero_lt_one.trans_le hb),← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  convert mul_le_mul_of_nonneg_right hq (Real.log_nonneg hb) using 1
  unfold price B
  ring

theorem piece_disc {v : ℝ} (hc : R.Margin c v) (hy : y ∈ J) (i m j : ℕ) :
    Slow.Taylor.Disc (fun z => h.piece i m j (c+z,y)) (2*Grid.width v c)
      (h.budgetPole i j (Grid.width v c)) := by
  have ha (z : ℂ) (hz : ‖z‖ ≤ 2*Grid.width v c) := hc.disc (d := c+z) (by simpa using hz)
  refine ⟨mul_pos two_pos hc.positive,?_,?_⟩
  · intro z hz
    have hb := ha z hz
    exact (h.piece_hol hb.1 (abs_pos.mp (hc.positive.trans hb.2.1)) hy i m j).comp_of_eq
      ((analyticAt_const.add analyticAt_id).prod analyticAt_const) rfl
  intro z hz
  exact h.fixed_bound (ha z hz).1 hc.positive (ha z hz).2.1.le hy i m j

end Small
end Family
end Hilbert16.Transfer.Cluster
