module

public import Hilbert16.Transfer.Relative.Derivatives
public import Hilbert16.Transfer.Residue.Series

@[expose] public section

/-! Concrete normalized poles satisfy the profile bounds
using the shifted lattice and the strengthened word budget. -/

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
open Relative

@[simp] lemma count_zero : h.count 0 = 0 := by simp [count]
lemma count_covers (i : ℕ) : R.ω*i ≤ F.A*h.count i := by
  have hi : 4*(R.ω*i)/F.A ≤ h.count i := Nat.le_ceil _
  rw [div_le_iff₀ F.B.pos] at hi
  linarith [mul_nonneg R.pos.le (Nat.cast_nonneg (α := ℝ) i)]

def poleDegree (i j : ℕ) := h.count i+2+h.count j
def estimatePrice (i j : ℕ) := h.basePrice (h.count i)^h.poleDegree i j * ∑' w,F.B.weightOf w
def regularPiece (i m j : ℕ) (x : ℂ × Y) := x.1^h.count i*h.piece i m j x

lemma estimate_pos (i j) : 0 ≤ h.estimatePrice i j :=
  mul_nonneg (pow_nonneg (zero_le_one.trans h.base_one) _) (tsum_nonneg F.B.wpos)

lemma budget_bound (hd : 0 < δ) (hl : δ ≤ 1) (i j) :
    h.budgetPole i j δ ≤ h.estimatePrice i j/δ^h.poleDegree i j := by
  let s := h.scale (h.count i) δ
  let D := h.poleDegree i j
  have he := pow_le_pow_left₀ (zero_le_one.trans h.scale_one) (h.scale_bound (n := h.count i) hd hl) D
  rw [div_pow] at he
  have ha : h.budgetPole i j δ = s^D*(∑' w,F.B.weightOf w) := by
    unfold budgetPole factor s D poleDegree
    rw [pow_add]; ring
  rw [ha,estimatePrice,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right he (tsum_nonneg F.B.wpos)

variable {e : ℝ} (he : F.Reach e)
include he

def profile (i m j : ℕ) : Profile R J (h.regularPiece i m j) (h.jet (h.count i) i m j) where
  C := 2*h.total (h.count i) e+h.estimatePrice i j
  pref := add_nonneg (mul_nonneg zero_le_two (h.total_pos _ _)) (h.estimate_pos _ _)
  K := 2*h.speed e
  base := mul_nonneg zero_le_two (h.speed_pos he).le
  hol k := h.jet_hol he (h.count_covers i) m j k
  bound k _ hy := (h.jet_bound he (h.count_covers i) hy m j k).trans
    (major_mono (h.total_pos _ _) (h.speed_pos he).le
      (by linarith [h.total_pos (h.count i) e,h.estimate_pos i j]) (by linarith [h.speed_pos he]) _)
  η := 1
  pos := one_pos
  short := le_rfl
  degree := h.poleDegree i j
  disk {c v} hc {d} hd {y} hy := by
    obtain ⟨hg,ha,hh⟩ := hc.disc (d := d) (by linarith [hc.positive])
    have hm := h.piece_hol hg (abs_pos.mp (hc.positive.trans ha)) hy i m j
    refine ⟨(analyticAt_fst.pow _).mul hm,?_⟩
    rw [regularPiece,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hg.one)).trans ?_
    exact ((h.fixed_bound hg hc.positive ha.le hy i m j).trans (h.budget_bound hc.positive hc.limited i j)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg zero_le_two (h.total_pos _ _))) (pow_nonneg hc.positive.le _))
  error {c v} hc hv {d} hd {y} hy k := by
    have hh : ‖d-c‖ ≤ 2*Grid.width v c := by linarith [hc.positive]
    have hb := hc.disc hh
    have hz : d ≠ 0 := by intro hz; simpa [hz] using abs_pos.mp (hc.positive.trans hb.2.1)
    have hs := h.speed_pos he
    refine (h.jet_error he (h.count_covers i) hy m j k hz hb.1.one (hv.disc hc hh)).trans ?_
    exact major_mono (mul_nonneg zero_le_two (h.total_pos _ _)) (mul_nonneg hs.le (norm_nonneg _))
      (le_add_of_nonneg_right (h.estimate_pos i j)) (by linarith [mul_le_mul_of_nonneg_left hb.2.2 hs.le]) k

end Small
end Family
end Hilbert16.Transfer.Cluster
