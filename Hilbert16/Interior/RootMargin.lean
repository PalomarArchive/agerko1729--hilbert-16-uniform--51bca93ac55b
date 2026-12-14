module

public import Hilbert16.Interior.JetRetention
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Derivative margin for a polynomial root separated from critical points

The bound is uniform in all coefficients and does not assume
a lower bound on the leading coefficient. Factor the derivative
over ℂ, integrate on a convex disc and estimate coefficients
on the unit circle.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def algebraic (a : Coeff m) : Polynomial ℂ := ∑ i, Polynomial.C (a i) * Polynomial.X^i.val

theorem algebraic_eval (a : Coeff m) (z : ℂ) : (algebraic a).eval z = poly a z := by
  simp [algebraic,Polynomial.eval_finsetSum,poly]

theorem algebraic_deriv (a : Coeff m) (z : ℂ) : (algebraic a).derivative.eval z = deriv (poly a) z := by
  have hd := (algebraic a).hasDerivAt z
  simp_rw [algebraic_eval] at hd
  exact hd.deriv.symm

theorem algebraic_degree (a : Coeff m) : (algebraic a).natDegree ≤ m := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ i.isLt)

theorem coeff_poly (a : Coeff m) (i : Fin (m+1)) : coeff i.val (poly a) 0 = a i := by
  rw [coeff,poly_deriv,Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self,Nat.factorial_ne_zero]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · simp [Nat.descFactorial_of_lt (show j.val < i.val from h)]
    simp [zero_pow (show j.val-i.val ≠ 0 by omega)]
  simp

theorem prod_ratio (T : Multiset ℂ) {x y : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ T, ‖y-z‖ ≤ C*‖x-z‖) :
    ‖(T.map (y - ·)).prod‖ ≤ C^T.card * ‖(T.map (x - ·)).prod‖ := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have h₁ := h z (Multiset.mem_cons_self ..)
    have h₂ := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,norm_mul]
    calc
      _ ≤ (C*‖x-z‖)*(C^s.card * ‖(s.map (x - ·)).prod‖) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      _ = _ := by ring

theorem poly_ratio (q : Polynomial ℂ) {x y : ℂ} {C : ℝ} (hC : 1 ≤ C) (hq : q.natDegree ≤ m)
    (h : ∀ z, q.eval z = 0 → ‖y-z‖ ≤ C*‖x-z‖) :
    ‖q.eval y‖ ≤ C^m * ‖q.eval x‖ := by
  by_cases he : q = 0
  · simp [he]
  have hp := prod_ratio q.roots (zero_le_one.trans hC)
    (fun z hz => h z ((Polynomial.mem_roots he).mp hz))
  have hc : C^q.roots.card ≤ C^m := pow_le_pow_right₀ hC ((Polynomial.card_roots' q).trans hq)
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots y,(IsAlgClosed.splits q).eval_eq_prod_roots x,
    norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)

theorem root_margin {H δ : ℝ} (hH : 1 ≤ H) (hδ : 0 < δ) {a : Coeff m} {x : ℂ}
    (hx : ‖x‖ ≤ H) (h₀ : poly a x = 0)
    (hs : ∀ z, deriv (poly a) z = 0 → δ ≤ ‖x-z‖) :
    ‖a‖ ≤ 2*H*(1+2*H/δ)^m * ‖deriv (poly a) x‖ := by
  let C := 1+2*H/δ
  let D := C^m * ‖deriv (poly a) x‖
  have hp : 0 ≤ H := zero_le_one.trans hH
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hd : 0 ≤ D := by unfold D; positivity
  have hb (y : ℂ) (hy : y ∈ closedBall 0 H) : ‖y-x‖ ≤ 2*H :=
    (norm_sub_le ..).trans (by linarith [mem_closedBall_zero_iff.mp hy])
  have ht (y : ℂ) (hy : y ∈ closedBall 0 H) : ‖deriv (poly a) y‖ ≤ D := by
    unfold D
    simp_rw [← algebraic_deriv]
    apply poly_ratio _ hc ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans (algebraic_degree a)))
    intro z hz
    rw [algebraic_deriv] at hz
    have hm : 2*H ≤ (2*H/δ)*‖x-z‖ := by
      calc
        _ = (2*H/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs _ hz) (by positivity)
    have hh := dist_triangle y x z
    simp only [dist_eq_norm] at hh
    unfold C
    linarith [hb y hy]
  have hu (y) (hy : y ∈ sphere (0:ℂ) 1) : ‖poly a y‖ ≤ D*(2*H) := by
    have hy : y ∈ closedBall 0 H := mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hy).le.trans hH)
    have h := (convex_closedBall (0:ℂ) H).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (at_poly a t).differentiableAt) ht (mem_closedBall_zero_iff.mpr hx) hy
    rw [h₀,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb y hy) hd)
  have h₁ : ‖a‖ ≤ D*(2*H) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [coeff_poly,one_pow,div_one] using coeff_cauchy zero_lt_one (fun t _ => at_poly a t) hu i.val
  calc
    _ ≤ D*(2*H) := h₁
    _ = _ := by unfold D C; ring

end Hilbert16.Interior.Scalar
