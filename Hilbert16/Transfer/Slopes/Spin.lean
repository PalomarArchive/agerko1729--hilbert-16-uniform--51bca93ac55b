module

public import Hilbert16.Transfer.Slopes.Angular
public import Hilbert16.Transfer.Residue.Series

@[expose] public section

/-! Relative angular separation, stable under multiplicative
perturbations having little phase compared with the ratio scale. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster.Residue.Grid

open Complex
variable {u z : ℂ} {v : ℝ}

structure Spin (u z : ℂ) (v : ℝ) : Prop where
  pos : 0 < v
  short : v ≤ 2
  angle : |z.im| ≤ Real.pi/2
  lower : v/2 ≤ |z.im|
  right : 0 < u.re
  error : |u.im| ≤ ‖u‖ * v/64

namespace Spin
variable (h : Spin u z v)
include h

lemma upos : 0 < ‖u‖ := h.right.trans_le ((le_abs_self _).trans (abs_re_le_norm _))

lemma bound : |u.im| ≤ ‖u‖/32 := by linarith [h.error,mul_le_mul_of_nonneg_left h.short h.upos.le]

lemma gain : 3/4*‖u‖ ≤ u.re := by
  have ha := norm_add_le (u.re:ℂ) ((u.im:ℂ)*I)
  rw [re_add_im,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,norm_I,mul_one,abs_of_pos h.right] at ha
  linarith [h.bound,h.upos]

lemma cosine : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc (abs_le.mp h.angle)

lemma sine : v/4 ≤ |Real.sin z.im| := by
  have hh : (1:ℝ)/2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg z.im), Real.mul_abs_le_abs_sin h.angle,h.lower]

lemma imaginary : u.re * |Real.sin z.im| - |u.im| ≤ |(u * exp (-z)).im| / Real.exp (-z.re) := by
  have he : (u*exp (-z)).im = (u.im*Real.cos z.im-u.re*Real.sin z.im)*Real.exp (-z.re) := by
    simp only [mul_im,exp_re,exp_im,neg_im,neg_re,Real.sin_neg,Real.cos_neg]; ring
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _),mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  have ht := abs_sub_abs_le_abs_sub (u.re*Real.sin z.im) (u.im*Real.cos z.im)
  rw [abs_sub_comm,abs_mul,abs_of_pos h.right,abs_mul] at ht
  linarith [mul_le_of_le_one_right (abs_nonneg u.im) (Real.abs_cos_le_one z.im)]

lemma real : -‖u*exp (-z)‖/8 < (u*exp (-z)).re := by
  have hv : -‖u‖/8 < u.re*Real.cos z.im + u.im*Real.sin z.im := by
    have hi := (neg_le_abs (u.im*Real.sin z.im)).trans_eq (abs_mul _ _)
    linarith [h.upos,h.bound,mul_nonneg h.right.le h.cosine,
      mul_le_of_le_one_right (abs_nonneg u.im) (Real.abs_sin_le_one z.im)]
  have hab := mul_lt_mul_of_pos_right hv (Real.exp_pos (-z.re))
  simp only [norm_mul,norm_exp,neg_re,mul_re,exp_re,exp_im,neg_im,Real.cos_neg,Real.sin_neg]
  linarith

lemma across : v/8 * ‖u*exp (-z)‖ ≤ |(u*exp (-z)).im| := by
  have he := mul_le_mul h.gain h.sine (by linarith [h.pos]) h.right.le
  have hh : v/8 * ‖u‖ ≤ |(u*exp (-z)).im|/Real.exp (-z.re) := by
    linarith [h.imaginary,h.error,mul_nonneg h.pos.le h.upos.le]
  simpa [norm_mul,norm_exp,mul_assoc] using (le_div_iff₀ (Real.exp_pos _)).mp hh

lemma vertical (he : Real.cos z.im ≤ 1/8) : Grid.vertical (u*exp (-z)) := by
  have ht : (7:ℝ)/8 ≤ |Real.sin z.im| := by
    nlinarith [h.cosine,Real.sin_sq_add_cos_sq z.im,sq_abs (Real.sin z.im),abs_nonneg (Real.sin z.im)]
  have hh : ‖u‖/2 ≤ |(u*exp (-z)).im|/Real.exp (-z.re) := by
    linarith [h.imaginary,h.bound,mul_le_mul h.gain ht (by norm_num) h.right.le,h.upos]
  unfold Grid.vertical
  rw [norm_mul,norm_exp,neg_re]
  linarith [(le_div_iff₀ (Real.exp_pos _)).mp hh]

end Spin
end Hilbert16.Transfer.Cluster.Residue.Grid

