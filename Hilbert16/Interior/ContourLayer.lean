module

public import Hilbert16.Interior.ContourLeverage

@[expose] public section

/-! # Endpoint and bulk estimates for a single fast layer -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def chargeH (v : Site) (p : Segment) (t : ℂ) :=
  p.2.1 * (position v p t / denom (q v) (δ v) (clock v p t))
def layer (v : Site) (p : Segment) (left : Bool) (a b : ℝ) (t : ℂ) :=
  Complex.exp (-a*distTo p left t) * power v left b (clock v p t)

theorem norm_layer (v p left a b t) : ‖layer v p left a b t‖ =
    Real.exp (-a*(distTo p left t).re + b*(height v (clock v p t) left).re) := by
  simp [layer,norm_power,Complex.norm_exp,Complex.mul_re,Real.exp_add]

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include h ht

theorem charge_bound : ‖chargeH v p t‖ ≤ 3*‖p.2.1‖ := by
  have hz := h.node ht
  have he : ‖position v p t‖/‖denom (q v) (δ v) (clock v p t)‖ ≤ 3 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hz.nonzero),position]
    linarith [hz.bounds.2,hz.lower,norm_nonneg (clock v p t)]
  rw [chargeH,norm_mul,norm_div,mul_comm 3]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

variable (left : Bool) {a b C : ℝ}

theorem layer_near (hs : 12*|b| ≤ a*‖q v‖) (hd : ‖distTo p left t‖ ≤ 2*(distTo p left t).re) :
    ‖layer v p left a b t‖ ≤ Real.exp |b| * Real.exp (-(a/2)*(distTo p left t).re) := by
  have he := mul_le_mul_of_nonneg_left (h.near_height ht left hd) (abs_nonneg b)
  rw [← abs_mul,mul_add,mul_one] at he
  have hv : |b| *(6*(distTo p left t).re/‖q v‖) ≤ a/2*(distTo p left t).re := by
    rw [← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (h.node ht).q_ne)]
    linarith [mul_le_mul_of_nonneg_right hs (h.between ht left).re]
  rw [norm_layer,← Real.exp_add,Real.exp_le_exp]
  linarith [le_abs_self (b*(height v (clock v p t) left).re)]

theorem layer_far (hv : Admissible e C v) (ha : 0 < a) (hc : 1+2*|b| ≤ a*C)
    (hd : (pivot C v).re ≤ (distTo p left t).re) :
    ‖layer v p left a b t‖ ≤ ‖L v‖⁻¹ := by
  have he := mul_le_mul_of_nonneg_left (h.far_height ht left hv) (abs_nonneg b)
  rw [← abs_mul] at he
  rw [pivot_re] at hd
  have hk := (mul_le_mul_of_nonneg_right hc (show 0 ≤ Real.log ‖L v‖ by linarith [hv.large]))
  have hl := (zero_lt_one.trans hv.inner).trans hv.span
  rw [norm_layer,← Real.exp_log hl,← Real.exp_neg,Real.exp_le_exp]
  linarith [le_abs_self (b*(height v (clock v p t) left).re),mul_le_mul_of_nonneg_left hd ha.le]

end Route

def initial (left : Bool) : Leg := if left then .first else .last
theorem first_speed (C v left) : (piece C v (initial left)).2.1 = pivot C v := by cases left <;> rfl
theorem first_near (C v left t) : distTo (piece C v (initial left)) left t = side left t*pivot C v := by
  cases left <;> simp [initial,distTo,piece]

namespace Admissible
variable {e : Bool} {C : ℝ} {v : Site} (h : Admissible e C v)
include h

theorem first_bound (left : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖distTo (piece C v (initial left)) left t‖ ≤ 2*(distTo (piece C v (initial left)) left t).re := by
  have hs := (Links.Action.side_time left ht).1
  rw [first_near,side_real]
  change ‖(↑(Interior.side left t):ℂ)*pivot C v‖ ≤ 2*((↑(Interior.side left t):ℂ)*pivot C v).re
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith [mul_le_mul_of_nonneg_left h.width hs]

theorem later (left : Bool) (i : Leg) (hi : i ≠ initial left) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (pivot C v).re ≤ (distTo (piece C v i) left t).re := by
  have hk : (pivot C v).re ≤ (if left then (piece C v i).1 else (piece C v i).2.2).re := by
    cases left <;> cases i <;> simp [initial,piece,Complex.add_re,h.central.le] at hi ⊢
  rw [distTo,Complex.add_re,side_real]
  exact hk.trans (le_add_of_nonneg_right (((h.along i).speed.scale (Links.Action.side_time left ht).1).re))

end Admissible
end Hilbert16.Interior.Contour

