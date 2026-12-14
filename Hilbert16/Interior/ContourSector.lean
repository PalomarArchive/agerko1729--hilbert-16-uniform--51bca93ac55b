module

public import Hilbert16.Interior.ContourInverse

@[expose] public section

/-! # Uniform linear cone estimates for the two reflected contours -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def im (e : Bool) (z : ℂ) := if e then z.im else -z.im
def gauge (e : Bool) (z : ℂ) := z.re + im e z

theorem abs_im (e z) : |im e z| = |z.im| := by cases e <;> simp [im]
theorem im_add (e x y) : im e (x+y) = im e x + im e y := by cases e <;> simp [im,add_comm]
theorem im_sub (e x y) : im e (x-y) = im e x - im e y := by cases e <;> simp [im]; ring
theorem im_mul (e) (c : ℝ) (z) : im e (↑c*z) = c*im e z := by cases e <;> simp [im,Complex.mul_im]
theorem im_le (e z) : |im e z| ≤ ‖z‖ := (abs_im e z).trans_le (Complex.abs_im_le_norm _)
theorem gauge_add (e x y) : gauge e (x+y) = gauge e x + gauge e y := by simp [gauge,im_add]; ring
theorem gauge_mul (e) (c : ℝ) (z) : gauge e (↑c*z) = c*gauge e z := by simp [gauge,im_mul,Complex.mul_re]; ring

structure Wedge (e : Bool) (z : ℂ) : Prop where
  re : 0 ≤ z.re
  phase : -z.re/100 ≤ im e z

namespace Wedge
variable {e : Bool} {z v : ℂ}

theorem zero : Wedge e 0 := ⟨le_rfl,by simp [im]⟩
theorem add (h : Wedge e z) (g : Wedge e v) : Wedge e (z+v) :=
  ⟨add_nonneg h.re g.re,by rw [im_add,Complex.add_re]; linarith [h.phase,g.phase]⟩
theorem scale (h : Wedge e z) {a : ℝ} (ha : 0 ≤ a) : Wedge e (↑a*z) := by
  constructor
  · simpa [Complex.mul_re] using mul_nonneg ha h.re
  rw [im_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [mul_le_mul_of_nonneg_left h.phase ha]

theorem lower (h : Wedge e z) : 9/10*‖z‖ ≤ gauge e z := by
  have hk := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg h.re,← abs_im e] at hk
  unfold gauge
  rcases le_total 0 (im e z) with hi|hi
  · rw [abs_of_nonneg hi] at hk
    linarith [norm_nonneg z]
  rw [abs_of_nonpos hi] at hk
  linarith [h.phase,h.re]

theorem upper (e z) : gauge e z ≤ 2*‖z‖ := by
  unfold gauge
  linarith [le_abs_self (im e z),im_le e z,le_abs_self z.re,Complex.abs_re_le_norm z]

theorem sum (h : Wedge e z) (g : Wedge e v) : ‖z‖+‖v‖ ≤ 3*‖z+v‖ := by
  have ht := upper e (z+v)
  rw [gauge_add] at ht
  linarith [h.lower,g.lower,norm_nonneg (z+v)]

theorem physical {q δ : ℂ} (h : Wedge e z) (k : Node q δ z) :
    -‖loc q δ z‖/10 ≤ (loc q δ z).re ∧ -‖loc q δ z‖/10 ≤ im e (loc q δ z) := by
  have hv := (Complex.abs_re_le_norm (loc q δ z-z)).trans k.closeness
  have hw := (im_le e (loc q δ z-z)).trans k.closeness
  rw [Complex.sub_re,abs_le] at hv
  rw [im_sub,abs_le] at hw
  constructor <;> linarith [h.re,h.phase,k.bounds.1,le_abs_self z.re,Complex.abs_re_le_norm z,norm_nonneg z]

end Wedge
end Hilbert16.Interior.Contour
