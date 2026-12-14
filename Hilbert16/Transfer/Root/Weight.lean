module

public import Hilbert16.Transfer.Root.Extent
public import Hilbert16.Interior.SectorFund

@[expose] public section

/-! The charge of a logarithmic residue absorbs the growth
of the logarithm even on a long contour. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)
open Transfer.Sector.Root

namespace Admissible
variable {s u : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
include h hs hs'

lemma envelope (out : Bool) (hu : u ≤ 2*‖Q v‖) :
    Transfer.Sector.Envelope s u (home v out) (Scene.coord out s (q v) (Q v)) := by
  have hq : 0 < ‖q v‖ := by linarith [h.inner]
  have hp := h.total_pos
  cases out
  · let a := Scene.ratio s (q v) (Q v)
    have hb := (h.ratios hs.le hs').1
    have he : ‖a‖ ≤ 8*Real.exp (s*(Real.log ‖q v‖-Real.log (2*‖Q v‖))) := by
      unfold a
      rw [ratio_norm_eq,Real.log_mul (by norm_num) hp.ne',
        show Real.log ‖q v‖-(Real.log 2+Real.log ‖Q v‖)=(Real.log ‖q v‖-Real.log ‖Q v‖)-Real.log 2 by ring,
        mul_sub s _ (Real.log 2),Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
      have hl : Real.exp (s*Real.log 2) ≤ 2 := by
        rw [← Real.exp_log (by norm_num : 0<(2:ℝ)),Real.log_exp,Real.exp_le_exp]
        exact mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) hs'
      rw [mul_comm _ (Real.exp (s*Real.log 2))]
      gcongr; linarith
    have ha := Transfer.Sector.Envelope.inner hs.le hq (by positivity) (hb.le.trans (by norm_num)) he
    exact ⟨ha.small,fun n hn => ha.growth n (hn.trans_le hu)⟩
  exact Transfer.Sector.Envelope.outer hs' (norm_pos_iff.mpr h.end_node.loc_ne) (by
    change u ≤ 8*‖loc (q v) (δ v) (Q v)‖; linarith [h.end_node.bounds.1])

lemma residue_weight (out : Bool) :
    ‖Scene.ratio s (q v) (Q v) * diff (q v) (home v out)‖ ≤ 50+1/s := by
  cases out
  · simp only [home,Bool.false_eq_true,↓reduceIte,diff,sub_self,mul_zero,norm_zero]; positivity
  let a := Scene.ratio s (q v) (Q v)
  let t := Real.log ‖Q v‖-Real.log ‖q v‖
  have ha : ‖a‖ ≤ 2 := (h.ratios hs.le hs').1.le
  have hq : 0 < ‖q v‖ := by linarith [h.inner]
  have ht : -2 ≤ t := by
    have he := Real.log_le_log hq (show ‖q v‖ ≤ 2*‖Q v‖ by linarith [h.reaches,h.span])
    rw [Real.log_mul (by norm_num) h.total_pos.ne'] at he
    unfold t; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hw : ‖a‖*t ≤ 1/s := by
    rw [le_div_iff₀ hs,show ‖a‖ = (Real.exp (s*t))⁻¹ by unfold a t; rw [ratio_norm_eq,← Real.exp_neg]; congr 1; ring,
      mul_assoc,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (s*t)]
  have hi : |(diff (q v) (Q v)).im| ≤ 8 := by
    simp only [diff,Complex.sub_im,Complex.log_im]
    linarith [abs_sub (Q v).arg (q v).arg,Complex.abs_arg_le_pi (Q v),Complex.abs_arg_le_pi (q v),Real.pi_le_four]
  have hr : |(diff (q v) (Q v)).re| ≤ t+4 := by
    simp only [diff,Complex.sub_re,Complex.log_re]
    change |t| ≤ t+4; rw [abs_le]; constructor <;> linarith
  have hu : ‖diff (q v) (home v true)‖ ≤ t+13 := by
    rw [show diff (q v) (home v true) = diff (q v) (Q v)+offset (q v) (δ v) (Q v) by
      unfold diff; change Complex.log (loc _ _ _) - _ = _
      rw [h.end_node.logarithm (add_nonneg h.start.le h.length_pos.le)]; ring]
    linarith [norm_add_le (diff (q v) (Q v)) (offset (q v) (δ v) (Q v)),
      h.end_node.near.1,Complex.norm_le_abs_re_add_abs_im (diff (q v) (Q v))]
  rw [norm_mul]
  change ‖a‖*_ ≤ _
  linarith [mul_le_mul_of_nonneg_left hu (norm_nonneg a)]

end Admissible
end Hilbert16.Interior.Contour
