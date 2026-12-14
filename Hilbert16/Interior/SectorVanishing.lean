module

public import Hilbert16.Interior.SectorDeviation

@[expose] public section

/-! # Positive powers absorb the logarithm of the clock quotient -/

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

lemma slow_norm (s : ℝ) (w : Point n Y) : ‖G.slow s w‖ = Real.exp (-s*(G.jump w).re) := by
  simp [slow,Complex.norm_exp,Complex.mul_re]

namespace Flight
variable {G} (h : G.Flight a)
include h
theorem rises : Tendsto (fun w => (G.jump w).re) a atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  have hs := h.small.norm
  rw [norm_zero] at hs
  filter_upwards [h.plane,hs.eventually_le_const (Real.exp_pos (-c))] with w hw hh
  rw [← hw.slow_one,G.slow_norm,Real.exp_le_exp] at hh
  linarith

theorem slow (hs : 0 < s) : Tendsto (G.slow s) a (𝓝 0) :=
  squeeze_zero_norm' (.of_forall fun w => (G.slow_norm s w).le)
    (Real.tendsto_exp_atBot.comp (h.rises.const_mul_atTop_of_neg (neg_lt_zero.mpr hs)))

theorem residue (hs : 0 < s) : Tendsto (G.residue s) a (𝓝 0) := by
  have hp := half_pos hs
  refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp (h.rises.const_mul_atTop_of_neg (neg_lt_zero.mpr hp)))
  filter_upwards [h.rises.eventually_ge_atTop 8,h.rises.eventually (Defects.poly_exp 2 1 hp)] with w hw hj
  have hi : |(G.jump w).im| ≤ 8 := by
    rw [jump,Contour.diff,Complex.sub_im,Complex.log_im,Complex.log_im]
    linarith [abs_sub (G.Q w).arg (G.q w).arg,Complex.abs_arg_le_pi (G.Q w),Complex.abs_arg_le_pi (G.q w),Real.pi_le_four]
  have hn := Complex.norm_le_abs_re_add_abs_im (G.jump w)
  rw [abs_of_nonneg (by linarith : 0 ≤ (G.jump w).re)] at hn
  rw [pow_one] at hj
  rw [Gauge.residue,norm_mul,G.slow_norm]
  have hf := (show ‖G.jump w‖ ≤ 2*(G.jump w).re by linarith).trans hj
  refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,comp_apply]; congr 1; ring

theorem detune {U : Point n Y → ℂ} (hu : Tendsto U a (𝓝 0)) :
    Tendsto (fun w => G.delta w.2*U w) a (𝓝 0) := by
  have hv := hu.norm.const_mul Contour.width
  rw [norm_zero,mul_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [h.plane] with w hw
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (G.small _ hw.ord).le (norm_nonneg _)

end Flight
end Gauge
end Canvas
end Hilbert16.Flags.Layout
