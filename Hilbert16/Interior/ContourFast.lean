module

public import Hilbert16.Interior.ContourLayer
public import Hilbert16.Interior.ContourCost

@[expose] public section

/-! # Uniform supremum and integral estimates of a fast profile -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def fastPrice (a b : ℝ) := 6+12*Real.exp |b|/a

theorem Cost.exponential (left : Bool) {a : ℝ} (ha : 0 ≤ a) :
    Cost (fun t => a*Real.exp (-a*Interior.side left t)) 1 := by
  have h : Cost (fun t => a*Real.exp (-a*t)) 1 := by
    refine ⟨fun t => 1-Real.exp (-a*t),fun t => a*Real.exp (-a*t),by fun_prop,fun t ht => ?_⟩
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.1)
    exact ⟨((((hasDerivAt_id' _).const_mul (-a)).exp).const_sub 1).congr_deriv (by ring),
      le_rfl,sub_nonneg.mpr he,sub_le_self _ (Real.exp_pos _).le⟩
  cases left
  · exact h.reflect
  exact h

namespace Admissible
variable {e : Bool} {C : ℝ} {v : Site} (h : Admissible e C v)
  {a b : ℝ} (left : Bool) (i : Leg) (ha : 0 < a) (hc : 1+2*|b| ≤ a*C) (hs : 12*|b| ≤ a*‖q v‖)
include h ha hc hs

theorem layer_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖layer v (piece C v i) left a b t‖ ≤ Real.exp |b| := by
  by_cases hi : i = initial left
  · subst i
    have he := (h.along _).layer_near ht left hs (h.first_bound left ht)
    apply he.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ((h.along _).between ht left).re
  exact ((h.along i).layer_far ht left h ha hc (h.later left i hi ht)).trans
    ((inv_le_one_of_one_le₀ (h.inner.trans h.span).le).trans (Real.one_le_exp (abs_nonneg _)))

theorem fast_cost : Cost (fun t => ‖chargeH v (piece C v i) t‖*‖layer v (piece C v i) left a b t‖) (fastPrice a b) := by
  by_cases hi : i = initial left
  · subst i
    let D := (pivot C v).re
    let B := 12*Real.exp |b|/a
    have hp : 0 < B := by unfold B; positivity
    have hd : 0 < a/2*D := mul_pos (half_pos ha) h.reach
    refine ((Cost.exponential left hd.le).scale hp.le).mono (by unfold fastPrice B; linarith) ?_
    intro t ht
    have he := (h.along _).layer_near ht left hs (h.first_bound left ht)
    rw [first_near,side_real] at he
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    have ht' := (h.along (initial left)).charge_bound ht
    rw [first_speed] at ht'
    have h₁ : ‖chargeH v (piece C v (initial left)) t‖ ≤ 6*D := by linarith [h.width]
    refine (mul_le_mul h₁ he (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
    change 6*D*(Real.exp |b| *Real.exp (-(a/2)*(Interior.side left t*D))) = _
    rw [show -(a/2)*(Interior.side left t*D) = -(a/2*D)*Interior.side left t by ring]
    unfold B
    field_simp
    ring
  have hp : 6 ≤ fastPrice a b := le_add_of_nonneg_right (by positivity)
  refine (Cost.const (by norm_num : (0:ℝ) ≤ 6)).mono hp fun t ht => ?_
  have he := (h.along i).layer_far ht left h ha hc (h.later left i hi ht)
  have hq : ‖chargeH v (piece C v i) t‖ ≤ 6*‖L v‖ := by
    linarith [(h.along i).charge_bound ht,h.speed_bound i]
  refine (mul_le_mul hq he (norm_nonneg _) (by positivity)).trans_eq ?_
  have hL := (zero_lt_one.trans (h.inner.trans h.span)).ne'
  rw [mul_assoc,mul_inv_cancel₀ hL,mul_one]

end Admissible
end Hilbert16.Interior.Contour

