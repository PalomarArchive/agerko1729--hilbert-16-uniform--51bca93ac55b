module

public import Hilbert16.Interior.ContourBranch

@[expose] public section

/-! # Size of the correction to physical position along a complex contour -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def width := principal.r/400
theorem width_pos : 0 < width := div_pos principal.pos (by norm_num)

def diff (q z : ℂ) := Complex.log z - Complex.log q
def ratio (q δ z : ℂ) := δ*q/z
def input (q δ z : ℂ) := (ratio q δ z,ratio q δ z * diff q z)
def offset (q δ z : ℂ) := principal.g (input q δ z)
def loc (q δ z : ℂ) := z * Complex.exp (offset q δ z)
def turn (q δ z : ℂ) := diff q z + offset q δ z
def denom (q δ z : ℂ) := loc q δ z + δ*q

structure Node (q δ z : ℂ) : Prop where
  inner : q ∈ Complex.slitPlane
  inside : z ∈ Complex.slitPlane
  size : ‖q‖ ≤ 10*‖z‖
  small : ‖δ‖ ≤ width

namespace Node
variable {q δ z : ℂ} (h : Node q δ z)
include h

theorem q_ne : q ≠ 0 := Complex.slitPlane_ne_zero h.inner
theorem z_ne : z ≠ 0 := Complex.slitPlane_ne_zero h.inside
theorem loc_ne : loc q δ z ≠ 0 := mul_ne_zero h.z_ne (Complex.exp_ne_zero _)

theorem diff_norm : ‖diff q z‖ ≤ 18 + ‖z‖/‖q‖ := by
  have hq := norm_pos_iff.mpr h.q_ne
  have hz := norm_pos_iff.mpr h.z_ne
  have hr := Real.log_le_sub_one_of_pos (div_pos hz hq)
  have hs := Real.log_le_sub_one_of_pos (div_pos hq hz)
  rw [Real.log_div hz.ne' hq.ne'] at hr
  rw [Real.log_div hq.ne' hz.ne'] at hs
  have ht : ‖q‖/‖z‖ ≤ 10 := (div_le_iff₀ hz).mpr h.size
  have ha : |(diff q z).re| ≤ 10 + ‖z‖/‖q‖ := by
    simp only [diff,Complex.sub_re,Complex.log_re,abs_le]
    constructor <;> linarith [div_pos hz hq]
  have hb : |(diff q z).im| ≤ 8 := by
    simp only [diff,Complex.sub_im,Complex.log_im]
    linarith [abs_sub z.arg q.arg,Complex.abs_arg_le_pi z,Complex.abs_arg_le_pi q,Real.pi_le_four]
  linarith [Complex.norm_le_abs_re_add_abs_im (diff q z)]

theorem ratio_norm : ‖ratio q δ z‖ ≤ 10*‖δ‖ := by
  rw [ratio,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr h.z_ne)]
  linarith [mul_le_mul_of_nonneg_left h.size (norm_nonneg δ)]

theorem valid : input q δ z ∈ closedBall 0 principal.r := by
  have he : ‖ratio q δ z‖*(‖z‖/‖q‖) = ‖δ‖ := by
    rw [ratio,norm_div,norm_mul]
    field_simp [h.q_ne,h.z_ne]
  have hs := h.small
  unfold width at hs
  have ha := h.ratio_norm
  rw [mem_closedBall_zero_iff,input,Prod.norm_def]
  refine max_le (by linarith [norm_nonneg δ]) ?_
  rw [norm_mul]
  have ht := mul_le_mul_of_nonneg_left h.diff_norm (norm_nonneg (ratio q δ z))
  rw [mul_add,he] at ht
  linarith [norm_nonneg δ]

theorem near : ‖offset q δ z‖ ≤ 1/100 ∧ ‖Complex.exp (offset q δ z)-1‖ ≤ 1/100 :=
  principal.near _ h.valid

theorem eqn : loc q δ z + δ*q*turn q δ z = z := by
  have he := principal.solves _ h.valid
  change Complex.exp (offset q δ z)+(δ*q/z)*offset q δ z+(δ*q/z)*diff q z-1 = 0 at he
  field_simp [h.z_ne] at he
  unfold loc turn
  linear_combination he

theorem closeness : ‖loc q δ z-z‖ ≤ ‖z‖/100 := by
  rw [show loc q δ z-z = z*(Complex.exp (offset q δ z)-1) by unfold loc; ring,norm_mul]
  linarith [mul_le_mul_of_nonneg_left h.near.2 (norm_nonneg z)]

theorem bounds : 99/100*‖z‖ ≤ ‖loc q δ z‖ ∧ ‖loc q δ z‖ ≤ 101/100*‖z‖ := by
  have hi := norm_sub_norm_le z (loc q δ z)
  rw [norm_sub_rev] at hi
  constructor <;> linarith [h.closeness,norm_sub_norm_le (loc q δ z) z]

theorem lower : ‖z‖/2 ≤ ‖denom q δ z‖ := by
  have hd : ‖δ‖ ≤ 1/100 := by have hs := h.small; unfold width at hs; linarith [principal.small]
  have hi := norm_sub_norm_le (loc q δ z) (denom q δ z)
  rw [show loc q δ z-denom q δ z = -(δ*q) by unfold denom; ring,norm_neg,norm_mul] at hi
  linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg q),h.size,h.bounds.1,norm_nonneg z]

theorem nonzero : denom q δ z ≠ 0 := norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr h.z_ne)).trans_le h.lower)

end Node
end Hilbert16.Interior.Contour
