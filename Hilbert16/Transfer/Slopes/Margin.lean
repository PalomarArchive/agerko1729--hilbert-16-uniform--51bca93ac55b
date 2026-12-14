module

public import Hilbert16.Transfer.Slopes.Unit

@[expose] public section

/-! A full Cauchy disk around each admissible slope. Its
radius is proportional to the height of the argument. -/

noncomputable section
namespace Hilbert16.Transfer.Cluster.Residue.Grid
open Complex
variable {R : Grid} {u z d c : ℂ} {v : ℝ}

def width (v : ℝ) (c : ℂ) := v*‖c‖/128

lemma Spin.real_margin (h : Spin u z v) : -‖u*exp (-z)‖/32 ≤ (u*exp (-z)).re := by
  have hv : -‖u‖/32 ≤ u.re*Real.cos z.im + u.im*Real.sin z.im := by
    have hi := (neg_le_abs (u.im*Real.sin z.im)).trans_eq (abs_mul _ _)
    linarith [h.bound,mul_nonneg h.right.le h.cosine,
      mul_le_of_le_one_right (abs_nonneg u.im) (Real.abs_sin_le_one z.im)]
  have hab := mul_le_mul_of_nonneg_right hv (Real.exp_pos (-z.re)).le
  simp only [norm_mul,norm_exp,neg_re,mul_re,exp_re,exp_im,neg_im,Real.cos_neg,Real.sin_neg]
  linarith

structure Margin (R : Grid) (c : ℂ) (v : ℝ) : Prop where
  pos : 0 < v
  short : v ≤ 2
  ne : 0 < ‖c‖
  tiny : R.K*‖c‖ < 1/16
  right : -‖c‖/32 ≤ c.re
  across : v/8 * ‖c‖ ≤ |c.im|

namespace Margin
variable (h : R.Margin c v)
include h

lemma positive : 0 < width v c := by unfold width; exact div_pos (mul_pos h.pos h.ne) (by norm_num)
lemma narrow : width v c ≤ ‖c‖/64 := by
  unfold width; linarith [mul_le_mul_of_nonneg_right h.short h.ne.le]
lemma small : ‖c‖ < 1 := by linarith [h.tiny, le_mul_of_one_le_left h.ne.le R.one]
lemma limited : width v c ≤ 1 := by linarith [h.narrow,h.small]

lemma disc (hd : ‖d-c‖ ≤ 2*width v c) :
    R.Good d ∧ width v c < |d.im| ∧ ‖d‖ ≤ 2*‖c‖ := by
  have hb := (abs_le.mp ((abs_norm_sub_norm_le d c).trans hd))
  have hr := (abs_le.mp ((abs_re_le_norm (d-c)).trans hd))
  have hi := (abs_im_le_norm (d-c)).trans hd
  rw [sub_re] at hr
  rw [sub_im,abs_sub_comm] at hi
  have hn : ‖d‖ ≤ 2*‖c‖ := by linarith [h.narrow,h.ne]
  refine ⟨⟨?_,?_⟩,?_,hn⟩
  · linarith [mul_le_mul_of_nonneg_left hn (zero_le_one.trans R.one),h.tiny]
  · linarith [h.narrow,h.ne,h.right]
  have hv : 16*width v c ≤ |c.im| := by unfold width; linarith [h.across]
  linarith [abs_sub_abs_le_abs_sub c.im d.im,h.positive]

end Margin
end Hilbert16.Transfer.Cluster.Residue.Grid
