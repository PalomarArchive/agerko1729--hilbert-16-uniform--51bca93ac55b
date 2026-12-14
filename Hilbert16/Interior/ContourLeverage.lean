module

public import Hilbert16.Interior.ContourPower
public import Hilbert16.Interior.ContourLeg

@[expose] public section

/-! # Logarithmic leverage of either anchored power -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

theorem leverage {x y b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hx : b ≤ x) (hy : b ≤ y) (h : |x-y| ≤ d) :
    |Real.log x - Real.log y| ≤ Real.log (1+d/b) := by
  have step x y (hx : b ≤ x) (hy : b ≤ y) (h : x-y ≤ d) : Real.log x - Real.log y ≤ Real.log (1+d/b) := by
    have hz := hb.trans_le hy
    rw [← Real.log_div (hb.trans_le hx).ne' hz.ne']
    refine Real.log_le_log (div_pos (hb.trans_le hx) hz) ?_
    calc
      x/y ≤ (y+d)/y := div_le_div_of_nonneg_right (by linarith) hz.le
      _ = 1+d/y := by rw [add_div,div_self hz.ne']
      _ ≤ 1+d/b := add_le_add_right (div_le_div_of_nonneg_left hd hb hy) _
  rw [abs_le] at h ⊢
  exact ⟨by linarith [step y x hy hx (by linarith)],step x y hx hy h.2⟩

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (left : Bool)
include h ht

theorem distance_bound : ‖distTo p left t‖ ≤ 3*‖L v‖ := by
  have hk := (h.between ht true).sum (h.between ht false)
  rw [h.split] at hk
  cases left <;> linarith [norm_nonneg (distTo p true t),norm_nonneg (distTo p false t)]

omit ht in
theorem distance : ‖clock v p t-anchor v left‖ = ‖distTo p left t‖ := by
  cases left
  · change ‖clock v p t-Q v‖ = _
    rw [← h.end_eq t,sub_add_cancel_left,norm_neg]
  change ‖q v+distTo p true t-q v‖ = _
  rw [add_sub_cancel_left]

theorem log_height : |(height v (clock v p t) left).re| ≤ 1 + Real.log (1+3*‖distTo p left t‖/‖q v‖) := by
  have hq := norm_pos_iff.mpr (h.node ht).q_ne
  have hz : ‖q v‖/3 ≤ ‖clock v p t‖ := by linarith [h.far ht]
  have ha : ‖q v‖/3 ≤ ‖anchor v left‖ := by
    cases left
    · change ‖q v‖/3 ≤ ‖Q v‖
      linarith [h.gauge_order,h.inner.lower,Wedge.upper e (Q v)]
    change ‖q v‖/3 ≤ ‖q v‖
    linarith
  have hl := leverage (by positivity) (norm_nonneg _) hz ha
    ((abs_norm_sub_norm_le _ _).trans_eq (h.distance (t:=t) left))
  rw [show ‖distTo p left t‖ / (‖q v‖/3) = 3*‖distTo p left t‖ / ‖q v‖ by ring] at hl
  rw [re_height]
  exact (abs_add_le _ _).trans (by linarith [(h.node ht).near.1,Complex.abs_re_le_norm (offset (q v) (δ v) (clock v p t))])

theorem near_height (hd : ‖distTo p left t‖ ≤ 2*(distTo p left t).re) :
    |(height v (clock v p t) left).re| ≤ 1+6*(distTo p left t).re/‖q v‖ := by
  have hq := norm_pos_iff.mpr (h.node ht).q_ne
  have hg := Real.log_le_sub_one_of_pos (show 0 < 1+3*‖distTo p left t‖/‖q v‖ by positivity)
  have hs : 3*‖distTo p left t‖/‖q v‖ ≤ 6*(distTo p left t).re/‖q v‖ :=
    div_le_div_of_nonneg_right (by linarith) hq.le
  linarith [h.log_height ht left]

theorem far_height {C : ℝ} (hv : Admissible e C v) :
    |(height v (clock v p t) left).re| ≤ 2*Real.log ‖L v‖ := by
  have hb := hv.inner.trans hv.span
  have hs : 1+3*‖distTo p left t‖/‖q v‖ ≤ 10*‖L v‖ := by
    have he := div_le_self (show 0 ≤ 3*‖distTo p left t‖ by positivity) hv.inner.le
    linarith [h.distance_bound ht left]
  have ht' := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by norm_num) (by linarith : ‖L v‖ ≠ 0)] at ht'
  linarith [h.log_height ht left,hv.large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

end Route
end Hilbert16.Interior.Contour
