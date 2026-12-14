module

public import Hilbert16.Interior.LinkActionCut

@[expose] public section

/-! # Parameter changes between logarithmic, linear and corrected clocks -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

def atTime (v : Params) (t : ℝ) := lower v*stretch (params v) t

def logTime (v : Params) (up : Bool) (t : ℝ) := side up (turn (params v) (side up t)/span v)
def lineTime (v : Params) (t : ℝ) := (atTime v t - lower v)/width v

structure Strict (v : Params) : Prop extends Corner v where
  lt : lower v < corrected v

namespace Strict
variable {v : Params} (h : Strict v) (up : Bool)
include h

theorem region : Region (params v) := Action.region h.toCorner
theorem width_pos : 0 < width v := sub_pos.mpr (h.toCorner.strict h.lt)
theorem span_pos : 0 < span v := by
  have he := h.toCorner.strict h.lt
  change lower v < lower v*Real.exp (span v) at he
  have hp := h.pos
  by_contra! hh
  exact he.not_ge (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr hh))

theorem lift_zero : atTime v 0 = lower v := by simp [atTime,stretch,h.region.zero]

theorem lift_one : atTime v 1 = upper v := by rw [atTime,stretch,total h.toCorner]; rfl

theorem log_zero : logTime v up 0 = 0 := by
  cases up <;> simp [logTime,side,h.region.zero,total h.toCorner,h.span_pos.ne']

theorem log_one : logTime v up 1 = 1 := by
  cases up <;> simp [logTime,side,h.region.zero,total h.toCorner,h.span_pos.ne']

theorem line_zero : lineTime v 0 = 0 := by simp [lineTime,h.lift_zero]
theorem line_one : lineTime v 1 = 1 := by rw [lineTime,h.lift_one,← width,div_self h.width_pos.ne']

theorem log_point (t : ℝ) : point up v (logTime v up t) = atTime v (side up t) := by
  rw [point,logTime,side_side,mul_div_cancel₀ _ h.span_pos.ne']
  rfl
theorem line_point (t : ℝ) : line v (lineTime v t) = atTime v t := by
  rw [line,lineTime,mul_div_cancel₀ _ h.width_pos.ne'];ring

theorem in_turn {t : ℝ} (ht : t ∈ Time) : turn (params v) t ∈ Icc 0 (span v) :=
  ⟨h.region.nonneg ht.1,(h.region.mono ht.1 (show (1:ℝ) ∈ Ici 0 by simp) ht.2).trans_eq (total h.toCorner)⟩

theorem in_log {t : ℝ} (ht : t ∈ Time) : logTime v up t ∈ Time := by
  have hh := h.in_turn (side_time up ht)
  exact side_time _ ⟨div_nonneg hh.1 h.span_pos.le,(div_le_one h.span_pos).mpr hh.2⟩

theorem in_lift {t : ℝ} (ht : t ∈ Time) : atTime v t ∈ Icc (lower v) (upper v) :=
  ⟨le_mul_of_one_le_right h.pos.le (h.region.one_le ht.1),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h.in_turn ht).2) h.pos.le⟩

theorem in_line {t : ℝ} (ht : t ∈ Time) : lineTime v t ∈ Time :=
  ⟨div_nonneg (sub_nonneg.mpr (h.in_lift ht).1) h.width_pos.le,
    (div_le_one h.width_pos).mpr (sub_le_sub_right (h.in_lift ht).2 _)⟩

theorem clock_eq {t : ℝ} (ht : 0 ≤ t) : clock v (atTime v t) = lower v+length v*t := by
  have he := (h.region.solved ht).2
  rw [clock,atTime,mul_div_cancel_left₀ _ h.pos.ne',stretch,Real.log_exp]
  change Real.exp _ + delta v * turn (params v) t = 1+length v/lower v*t at he
  have hh := congrArg (lower v * ·) he
  rw [mul_add,mul_add,mul_one,← mul_assoc (lower v) (length v/lower v),mul_div_cancel₀ _ h.pos.ne'] at hh
  linarith

theorem log_rate {t : ℝ} (ht : t ∈ Time) :
    HasDerivAt (logTime v up) ((params v).1/clockRate (params v) (side up t)/span v) t := by
  have hb := ((h.region.deriv (side_time up ht).1).comp t (side_deriv up t)).div_const (span v)
  refine ((side_deriv up _).comp t hb).congr_deriv ?_
  cases up <;> simp [Additive.slope,neg_div]

theorem line_rate {t : ℝ} (ht : t ∈ Time) : HasDerivAt (lineTime v)
    (length v * (stretch (params v) t / clockRate (params v) t) / width v) t := by
  have hh := ((h.region.deriv ht.1).exp.const_mul (lower v)).sub_const (lower v)
  refine (hh.div_const (width v)).congr_deriv ?_
  change lower v * (stretch (params v) t * (length v / lower v / clockRate (params v) t)) / width v = _
  simp only [div_eq_mul_inv]
  linear_combination (length v*stretch (params v) t*(clockRate (params v) t)⁻¹*(width v)⁻¹) * (mul_inv_cancel₀ h.pos.ne')

end Strict
end Hilbert16.Interior.Links.Action

