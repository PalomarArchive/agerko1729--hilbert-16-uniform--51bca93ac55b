module

public import Hilbert16.Interior.ContourSegment

@[expose] public section

/-! # A logarithmic pivot analytic in the complex length -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

inductive Leg where
  | first
  | middle
  | last
  deriving DecidableEq

def pivot (C : ℝ) (v : Site) := C * Complex.log (L v)
def strip (C : ℝ) (v : Site) := L v - (pivot C v + pivot C v)

def piece (C : ℝ) (v : Site) : Leg → Segment
  | .first => (0,pivot C v,strip C v+pivot C v)
  | .middle => (pivot C v,strip C v,pivot C v)
  | .last => (pivot C v+strip C v,pivot C v,0)

structure Admissible (e : Bool) (C : ℝ) (v : Site) : Prop where
  positive : 0 < C
  start : 0 < (q v).re
  phase : -(q v).re/250 < im e (q v)
  direction : -(L v).re/250 < im e (L v)
  inner : 1 < ‖q v‖
  span : ‖q v‖ < ‖L v‖
  large : 500 < Real.log ‖L v‖
  depth : 100*(pivot C v).re < (L v).re
  small : ‖δ v‖ < width

theorem pivot_re (C v) : (pivot C v).re = C*Real.log ‖L v‖ := by simp [pivot,Complex.mul_re,Complex.log_re]

namespace Admissible
variable {e : Bool} {C : ℝ} {v : Site} (h : Admissible e C v)
include h
theorem reach : 0 < (pivot C v).re := by rw [pivot_re]; exact mul_pos h.positive (by linarith [h.large])
theorem length_pos : 0 < (L v).re := by linarith [h.reach,h.depth]
theorem q_wedge : Wedge e (q v) := ⟨h.start.le,by linarith [h.phase,h.start]⟩
theorem pivot_im : |im e (pivot C v)| ≤ (pivot C v).re/100 := by
  rw [pivot_re,abs_im,pivot,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.log_im,abs_mul,abs_of_pos h.positive]
  have he : |(L v).arg| ≤ Real.log ‖L v‖ / 100 := by
    linarith [Complex.abs_arg_le_pi (L v),Real.pi_le_four,h.large]
  linarith [mul_le_mul_of_nonneg_left he h.positive.le]

theorem width : ‖pivot C v‖ ≤ 2*(pivot C v).re := by
  have he := Complex.norm_le_abs_re_add_abs_im (pivot C v)
  rw [abs_of_pos h.reach,← abs_im e] at he
  linarith [h.pivot_im,h.reach]

theorem end_wedge : Wedge e (pivot C v) := ⟨h.reach.le,by linarith [(abs_le.mp h.pivot_im).1]⟩
theorem central : 0 < (strip C v).re := by
  simp only [strip,Complex.sub_re,Complex.add_re]
  linarith [h.depth,h.reach]
theorem mid_wedge : Wedge e (strip C v) := by
  refine ⟨h.central.le,?_⟩
  simp only [strip,Complex.sub_re,Complex.add_re,im_sub,im_add]
  linarith [h.depth,h.direction,(abs_le.mp h.pivot_im).2,h.reach]

theorem along (i : Leg) : Route e v (piece C v i) := by
  have he : (piece C v i).1 + (piece C v i).2.1 + (piece C v i).2.2 = L v := by
    cases i <;> simp only [piece,strip] <;> ring
  cases i
  · exact ⟨h.q_wedge,h.start,h.small.le,.zero,h.end_wedge,h.mid_wedge.add h.end_wedge,he⟩
  · exact ⟨h.q_wedge,h.start,h.small.le,h.end_wedge,h.mid_wedge,h.end_wedge,he⟩
  exact ⟨h.q_wedge,h.start,h.small.le,h.end_wedge.add h.mid_wedge,h.end_wedge,.zero,he⟩

theorem speed (i : Leg) : 0 < (piece C v i).2.1.re := by
  cases i
  · exact h.reach
  · exact h.central
  exact h.reach

theorem outer_bound : ‖Q v‖ ≤ 2*‖L v‖ := by unfold Q; linarith [norm_add_le (q v) (L v),h.span]

theorem speed_bound (i : Leg) : ‖(piece C v i).2.1‖ ≤ 2*‖L v‖ := by
  have he := Complex.abs_re_le_norm (L v)
  rw [abs_of_pos h.length_pos] at he
  have hb : ‖pivot C v‖ ≤ ‖L v‖/2 := by linarith [h.width,h.reach,h.depth]
  have hs : ‖strip C v‖ ≤ 2*‖L v‖ := by
    unfold strip
    linarith [norm_sub_le (L v) (pivot C v+pivot C v),norm_add_le (pivot C v) (pivot C v)]
  cases i
  · exact hb.trans (by linarith [norm_nonneg (L v)])
  · exact hs
  exact hb.trans (by linarith [norm_nonneg (L v)])

end Admissible
end Hilbert16.Interior.Contour
