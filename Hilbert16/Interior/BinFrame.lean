module

public import Hilbert16.Interior.BinMargin

@[expose] public section

/-!
# Affine boxes with a moving scale

The numerator is raised by at most one degree under
the scale correction. Both the horizontal velocity
and the logarithmic derivative of the scale are kept
in the formula.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

theorem eval_smul (d : ℂ) (a : Coeff m) (z : ℂ) : poly (d • a) z = d * poly a z := by
  simp [poly,Finset.mul_sum,mul_assoc]

theorem eval_add (a b : Coeff m) (z : ℂ) : poly (a+b) z = poly a z + poly b z := by
  simp [poly,add_mul,Finset.sum_add_distrib]

theorem eval_sub (a b : Coeff m) (z : ℂ) : poly (a-b) z = poly a z - poly b z := by
  simp [poly,sub_mul,Finset.sum_sub_distrib]

def append (a : Coeff m) : Coeff (m+1) := Fin.snoc a 0

def raise (a : Coeff m) : Coeff (m+1) := Fin.cons 0 a

theorem eval_append (a : Coeff m) (z : ℂ) : poly (append a) z = poly a z := by
  unfold poly append
  rw [Fin.sum_univ_castSucc]
  simp

theorem eval_raise (a : Coeff m) (z : ℂ) : poly (raise a) z = z * poly a z := by
  unfold poly raise
  rw [Fin.sum_univ_succ]
  simp [pow_succ,mul_comm,mul_left_comm,Finset.mul_sum]

def boosted (a b : Coeff m) (s γ : ℂ) := s • append a - γ • raise b

theorem boosted_eval (a b : Coeff m) (t γ u : ℂ) :
    poly (boosted a b t γ) u = t*poly a u - γ*(u*poly b u) := by
  rw [boosted,eval_sub,eval_smul,eval_smul,eval_append,eval_raise]

def binNum (a b : Coeff m) (t γ c r : ℂ) :=
  (r*poly b c)⁻¹ • frameAt (boosted a b t γ) c r

theorem bin_equation {a b : Coeff m} {t γ c r u v du : ℂ}
    (hu : u = c+r*v) (hd : poly a u = poly b u*du) :
    poly (binNum a b t γ c r) v = poly (denominatorAt b c r) v * ((t*du-γ*u)/r) := by
  rw [binNum,eval_smul,frame_eval,boosted_eval,denominator_eval,← hu,hd]
  simp only [mul_inv_rev,div_eq_mul_inv]
  ring

theorem normalized_bounds (m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ (a : Coeff (m+1)) (b : Coeff m), Guard b →
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖rat ((a,b),z)‖ ≤ C*‖a‖ ∧ c*‖a‖ ≤ size (m+1) rat ((a,b),z) := by
  obtain ⟨c,hc,C,hC,h⟩ := jet_bounds (m+1) m (isCompact_closedBall (0:ℂ) 1) (2^m)
    (show 0 < (1/2:ℝ)^m by positivity)
  exact ⟨c,hc,C,hC,fun a b hb z hz => h a b z (mem_closedBall_zero_iff.mpr hz) hb.coefficients (hb.lower _ hz)⟩

end Hilbert16.Interior.Scalar

