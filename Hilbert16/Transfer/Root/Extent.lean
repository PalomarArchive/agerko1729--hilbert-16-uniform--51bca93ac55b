module

public import Hilbert16.Transfer.Root.Walk

@[expose] public section

/-! Physical and angular controls for the logarithmic terms. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

lemma ratio_norm_eq (s : ℝ) (w z : ℂ) :
    ‖Transfer.Sector.Root.Scene.ratio s w z‖=Real.exp (s*(Real.log ‖w‖-Real.log ‖z‖)) := by
  rw [Transfer.Sector.Root.Scene.ratio,norm_div,Transfer.Sector.power_norm,Transfer.Sector.power_norm,
    mul_sub,Real.exp_sub]

lemma ratio_under {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) {w z : ℂ} (hw : 0 < ‖w‖) (hz : 0 < ‖z‖)
    (hb : ‖w‖<2*‖z‖) : ‖Transfer.Sector.Root.Scene.ratio s w z‖ < 2 := by
  rw [ratio_norm_eq,← Real.exp_log (by norm_num : 0 < (2:ℝ)),Real.exp_lt_exp]
  have hv := Real.log_lt_log hw hb
  rw [Real.log_mul (by norm_num) hz.ne'] at hv
  rcases le_total (Real.log ‖w‖-Real.log ‖z‖) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hs hn).trans_lt (Real.log_pos (by norm_num))
  exact (mul_le_of_le_one_left hn hu).trans_lt (by linarith)

def extent (v : Site) := 20 + Real.log ‖Q v‖

namespace Admissible
include h

lemma log_bound {w : ℂ} (hb : 8<‖q v‖) (hl : ‖q v‖ ≤ 4*‖w‖) (hu : ‖w‖ ≤ 4*‖Q v‖) :
    ‖diff (q v) w‖ ≤ extent v := by
  have hw : 1 ≤ ‖w‖ := by linarith
  have hz : 1 ≤ ‖Q v‖ := by linarith [h.reaches,h.span]
  have hr := Real.log_le_log (by linarith : 0<‖w‖) hu
  have hq := Real.log_le_log (by linarith : 0<‖q v‖) hl
  rw [Real.log_mul (by norm_num) h.total_pos.ne'] at hr
  rw [Real.log_mul (by norm_num) (by linarith)] at hq
  have hs : |(diff (q v) w).re| ≤ 4+Real.log ‖Q v‖ := by
    simp only [diff,Complex.sub_re,Complex.log_re,abs_le]
    constructor <;> linarith [Real.log_nonneg h.inner.le,Real.log_nonneg hz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hi : |(diff (q v) w).im| ≤ 8 := by
    simp only [diff,Complex.sub_im,Complex.log_im]
    linarith [abs_sub w.arg (q v).arg,Complex.abs_arg_le_pi w,Complex.abs_arg_le_pi (q v),Real.pi_le_four]
  unfold extent; linarith [Complex.norm_le_abs_re_add_abs_im (diff (q v) w)]

lemma home_range (out : Bool) (hb : 8*(max 1 d)<‖q v‖) :
    home v out ∈ (Transfer.Sector.half e d).region ∧ ‖q v‖ ≤ 4*‖home v out‖ ∧ ‖home v out‖ ≤ 4*‖Q v‖ := by
  rw [← (h.itinerary out).2.2.2]
  exact h.walk_range _ _ ⟨zero_le_one,le_rfl⟩ hb

lemma ratios {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    let g := Transfer.Sector.Root.Scene.ratio s
    ‖g (q v) (Q v)‖ < 2 ∧ 1/2 < ‖g (home v true) (Q v)‖ ∧ ‖g (home v true) (Q v)‖ < 2 := by
  let w := loc (q v) (δ v) (Q v)
  have hi := h.end_node.bounds
  have hw := norm_pos_iff.mpr h.end_node.loc_ne
  have hz := h.total_pos
  refine ⟨ratio_under hs hu (by linarith [h.inner]) hz (by linarith [h.span,h.reaches]),
    ?_,ratio_under hs hu hw hz (by change ‖w‖ < _; unfold w; linarith [hi.2])⟩
  have ht := ratio_under hs hu hz hw (by linarith [hi.1])
  change 1/2 < ‖Transfer.Sector.Root.Scene.ratio s w (Q v)‖
  rw [Transfer.Sector.Root.Scene.ratio,norm_div,lt_div_iff₀ (norm_pos_iff.mpr (Transfer.Sector.power_nz _ _))]
  rw [Transfer.Sector.Root.Scene.ratio,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (Transfer.Sector.power_nz _ _))] at ht
  unfold w; linarith

end Admissible
end Hilbert16.Interior.Contour
