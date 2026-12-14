module

public import Hilbert16.Transfer.Residue.Rows

@[expose] public section

/-! An independent damping parameter, with its reserve
expressed in terms of the real action. -/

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

lemma norm_damping (w) : ‖h.damping w‖ = Real.exp (-R.ω*w.re) := by
  simp [damping,Complex.norm_exp,Complex.mul_re]

structure Reserve (n : ℕ) (δ : ℝ) (c w : ℂ) : Prop where
  good : R.Good c
  pos : 0 < δ
  angle : δ < |c.im|
  size : 4 ≤ R.ω*w.re
  affordable : h.price n δ c ≤ w.re/2

lemma polynomial (n : ℕ) : ∃ C ≥ (1:ℝ), ∀ z : ℂ, ‖z‖ ≠ 0 →
    h.scale n (2*‖z‖)⁻¹ ≤ C*(2+‖z‖) := by
  let C := 2+4*((n:ℝ)+1)/R.ω
  have hp := R.pos
  have hc : 2 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,fun z hz => ?_⟩
  unfold scale Grid.costMore
  refine max_le ?_ (max_le ?_ ?_)
  · rw [inv_inv]; linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg z)]
  · linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg z),norm_nonneg z]
  rw [show 2*((n:ℝ)+1)/(R.ω*(2*‖z‖)⁻¹)=(C-2)*‖z‖ by unfold C; field_simp; ring]
  linarith [norm_nonneg z]

variable {h} {w : ℂ} (hr : h.Reserve n δ c w)

include hr

lemma Reserve.bound : h.ratio n δ (c,h.damping w) ≤ Real.exp (-R.ω*w.re/2) := by
  rw [ratio,h.norm_damping,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hr.affordable R.pos.le]

lemma Reserve.mem : (c,h.damping w) ∈ h.field n δ := by
  refine ⟨hr.good,hr.angle,hr.bound.trans_lt ?_⟩
  rw [neg_mul,neg_div,Real.exp_neg,← one_div,one_div_lt_one_div (Real.exp_pos _) two_pos]
  linarith [Real.add_one_le_exp (R.ω*w.re/2),hr.size]

lemma Reserve.tail (hy : y ∈ J) (hn : 4*(R.ω*i) ≤ F.A*(n+1)) (m N : ℕ) :
    ‖h.packet i m ((c,h.damping w),y) - ∑ j ∈ Finset.range N, h.entry i m j ((c,h.damping w),y)‖ ≤
      2*h.factor n δ * Real.exp (-(N:ℝ)*R.ω*w.re/2) := by
  have he := h.tail hr.pos hn (x := ((c,h.damping w),y)) ⟨hr.mem,hy⟩ m N
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two h.factor_pos))
  have hp : 0 ≤ h.ratio n δ (c,h.damping w) := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (pow_le_pow_left₀ hp hr.bound N).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

end Small
end Family
end Hilbert16.Transfer.Cluster

