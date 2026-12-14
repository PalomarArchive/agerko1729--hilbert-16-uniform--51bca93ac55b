module

public import Hilbert16.Interior.RootShift

@[expose] public section

/-!
# A compact denominator margin from separation of poles

The shifted state is scaled to the closed unit disc. A
factorization counted with multiplicity gives upper and
lower bounds on that disc and hence a coefficient bound.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def frameAt (a : Coeff m) (c r : ℂ) := dilate (shift a c) r

def denominatorAt (a : Coeff m) (c r : ℂ) := (poly a c)⁻¹ • frameAt a c r

theorem frame_eval (a : Coeff m) (c r z : ℂ) : poly (frameAt a c r) z = poly a (c+r*z) := by
  rw [frameAt,poly_dilate,poly_shift]

theorem denominator_eval (a : Coeff m) (c r z : ℂ) :
    poly (denominatorAt a c r) z = poly a (c+r*z)/poly a c := by
  rw [denominatorAt,← frame_eval]
  simp [poly,div_eq_inv_mul,Finset.mul_sum,mul_assoc]

structure Guard (a : Coeff m) : Prop where
  coefficients : ‖a‖ ≤ 2^m
  lower : ∀ z : ℂ, ‖z‖ ≤ 1 → (1/2:ℝ)^m ≤ ‖poly a z‖

private theorem single {b c r z : ℂ} (hr : r ≠ 0) (hb : 2*‖r‖ ≤ ‖c-b‖) (hz : ‖z‖ ≤ 1) :
    1/2 ≤ ‖(c+r*z-b)/(c-b)‖ ∧ ‖(c+r*z-b)/(c-b)‖ ≤ 2 := by
  have h : 0 < ‖c-b‖ := (mul_pos (by norm_num) (norm_pos_iff.mpr hr)).trans_le hb
  have he := abs_norm_sub_norm_le (c+r*z-b) (c-b)
  rw [show c+r*z-b-(c-b) = r*z by ring,norm_mul,abs_le] at he
  have hu : ‖r‖*‖z‖ ≤ ‖r‖ := mul_le_of_le_one_right (norm_nonneg _) hz
  rw [norm_div,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

theorem guard {a : Coeff m} {k : ℕ} (hk : k ≤ m) {b : Fin k → ℂ} {l c r : ℂ}
    (hl : l ≠ 0) (hr : r ≠ 0) (he : ∀ z, poly a z = l*∏ i, (z-b i))
    (hb : ∀ i, 2*‖r‖ ≤ ‖c-b i‖) : poly a c ≠ 0 ∧ Guard (denominatorAt a c r) := by
  have hn : poly a c ≠ 0 := by
    rw [he]
    exact mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun i _ =>
      norm_pos_iff.mp ((mul_pos (by norm_num) (norm_pos_iff.mpr hr)).trans_le (hb i)))
  let d := denominatorAt a c r
  have H (z : ℂ) (hz : ‖z‖ ≤ 1) : (1/2:ℝ)^m ≤ ‖poly d z‖ ∧ ‖poly d z‖ ≤ 2^m := by
    let v := fun i => (c+r*z-b i)/(c-b i)
    have ht : poly d z = ∏ i, v i := by
      rw [denominator_eval,he,he,mul_div_mul_left _ _ hl,← Finset.prod_div_distrib]
    have h := fun i => single hr (hb i) hz
    rw [ht,norm_prod]
    constructor
    · calc
        _ ≤ (1/2:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = ∏ _ : Fin k, (1/2:ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (by intros; norm_num) fun i _ => (h i).1
    calc
      _ ≤ ∏ _ : Fin k, (2:ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).2)
      _ = (2:ℝ)^k := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hu (z : ℂ) (hz : z ∈ closedBall 0 1) := (H z (mem_closedBall_zero_iff.mp hz)).2
  refine ⟨hn,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_,fun z h => (H z h).1⟩
  simpa only [coeff_poly,one_pow,div_one] using coeff_cauchy zero_lt_one (fun t _ => at_poly d t)
    (fun z h => hu z (sphere_subset_closedBall h)) i.val

end Hilbert16.Interior.Scalar
