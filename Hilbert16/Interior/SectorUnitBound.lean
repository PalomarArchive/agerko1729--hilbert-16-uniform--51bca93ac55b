module

public import Hilbert16.Interior.SectorOffset

@[expose] public section

/-! # Radius available for substituting the generated slow amplitude -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

lemma slack_bound (D : Pivots L r) {x y : ℂ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : ‖x-(D.u:ℂ)‖ < D.u/2000) (hy : ‖y-(D.v:ℂ)‖ < D.v/10) :
    ‖Complex.exp (-(s:ℂ)*slack D (x,y))‖ < 2 := by
  have hu := abs_norm_sub_norm_le x (D.u:ℂ)
  have hv := abs_norm_sub_norm_le y (D.v:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg D.small.le,abs_le] at hu
  rw [Complex.norm_real,Real.norm_of_nonneg D.large.le,abs_le] at hv
  have ha : 0 < ‖x‖ := by linarith [D.small]
  have hb : 0 < ‖y‖ := by linarith [D.large]
  have hh : ‖x‖*D.v < 2*(‖y‖*D.u) := by
    have hi := mul_lt_mul_of_pos_right (show ‖x‖ < 11/10*D.u by linarith [D.small]) D.large
    have hj := mul_lt_mul_of_pos_right (show 9/10*D.v < ‖y‖ by linarith) D.small
    linarith [mul_pos D.small D.large]
  have he := Real.log_lt_log (mul_pos ha D.large) hh
  rw [Real.log_mul ha.ne' D.large.ne',Real.log_mul (by norm_num) (mul_pos hb D.small).ne',
    Real.log_mul hb.ne' D.small.ne'] at he
  have hj : -(slack D (x,y)).re < Real.log 2 := by
    simp only [slack,Complex.sub_re,Complex.log_re,Complex.ofReal_re]; linarith
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Complex.norm_exp,← Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_lt_exp,neg_mul,
    Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← mul_neg]
  rcases le_total 0 (-(slack D (x,y)).re) with hl|hl
  · exact (mul_le_of_le_one_left hl hs').trans_lt hj
  exact (mul_nonpos_of_nonneg_of_nonpos hs hl).trans_lt hp

theorem fixed_bound (hs : 0 ≤ s) (hs' : s ≤ 1) {y : Y} (hy : y∈J) : ‖G.fixed s y‖ < 2 :=
  slack_bound D hs hs' (G.centre_near hy) (by simp [D.large])

variable {G}
theorem Flight.unit_bound (h : G.Flight a) (hs : 0 ≤ s) (hs' : s ≤ 1) : ∀ᶠ w in a,‖G.unit s w‖ < 2 := by
  filter_upwards [h.near,h.outer.eventually (ball_mem_nhds _ (div_pos D.large (by norm_num : (0:ℝ)<10)))] with w hx hy
  rw [dist_eq_norm] at hy
  exact slack_bound D hs hs' hx hy

end Gauge
end Canvas
end Hilbert16.Flags.Layout
