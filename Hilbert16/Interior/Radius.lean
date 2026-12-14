module

public import Hilbert16.Interior.PolePreparation

@[expose] public section

/-! # Positive monomial representatives of coefficient ratios -/

noncomputable section
open Set
namespace Hilbert16.Interior.Base

variable {α ι : Type} [Fintype ι] {ε : ℝ}

structure Radius (α : Type) where
  scale : α → ℝ
  weight : ℚ
  nonneg : ∀ p, 0 ≤ scale p

def Radius.eval (R : Radius α) (p : α) (τ : ℝ) := R.scale p * τ^(R.weight:ℝ)

theorem Radius.eval_pos_iff (R : Radius α) (p : α) {τ} (ht : 0 < τ) :
    0 < R.eval p τ ↔ 0 < R.scale p := mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht _)

def Radius.ratio (R S : Radius α) (n : ℕ) : Radius α :=
  ⟨fun p => (R.scale p / S.scale p) ^ (n:ℝ)⁻¹, (R.weight-S.weight)/(n:ℚ),
    fun p => Real.rpow_nonneg (div_nonneg (R.nonneg p) (S.nonneg p)) _⟩

theorem Radius.eval_ratio (R S : Radius α) (n : ℕ) (p : α) {τ} (ht : 0 < τ) :
    (R.ratio S n).eval p τ = (R.eval p τ / S.eval p τ)^(n:ℝ)⁻¹ := by
  unfold Radius.eval Radius.ratio
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
  rw [div_eq_mul_inv ((R.weight:ℝ)-(S.weight:ℝ)),Real.rpow_mul ht.le,
    ← Real.mul_rpow (div_nonneg (R.nonneg p) (S.nonneg p)) (Real.rpow_nonneg ht.le _),
    Real.rpow_sub ht,div_mul_div_comm]

namespace Label

variable (A : Label α ι ε) (p : α)

def clock (x : ℝ) := side A.direction (A.center p) x
def bare (x : ℝ) (i : ι) := (A.chart.lead i).eval p (A.center p) (A.clock p x)
def unit (x : ℝ) := A.chart.shape (A.chart.args p (A.center p) (A.clock p x))
def radius (i : ι) : Radius α :=
  ⟨fun p => ‖(A.chart.lead i).coefficient p (A.center p)‖,(A.chart.lead i).weight,fun _ => norm_nonneg _⟩

theorem eval_radius {x} (hx : x ∈ A.region p) (i : ι) :
    (A.radius i).eval p (A.clock p x) = ‖A.bare p x i‖ := by
  have ht : 0 < A.clock p x := hx.1
  simp [radius,Radius.eval,bare,Term.eval,abs_of_pos (Real.rpow_pos_of_pos ht _)]

theorem run_eq (x) (i : ι) : A.run p x i = A.bare p x i * A.unit p x i := rfl

theorem close {x} (hx : x ∈ A.region p) (i : ι) : ‖A.unit p x i-1‖ < ε :=
  A.chart.margin _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self A.chart.pos.le) hx.2)) i

theorem bounds {x} (hx : x ∈ A.region p) (he : ε ≤ 1/2) (i : ι) :
    1/2 ≤ ‖A.unit p x i‖ ∧ ‖A.unit p x i‖ ≤ 2 := by
  have ha := (abs_norm_sub_norm_le (A.unit p x i) 1).trans_lt (A.close p hx i)
  rw [norm_one,abs_lt] at ha
  constructor <;> linarith

theorem representative {x} (hx : x ∈ A.region p) (he : ε ≤ 1/2) (i : ι) :
    let r := (A.radius i).eval p (A.clock p x)
    ‖A.run p x i‖ ≤ 2*r ∧ r ≤ 2*‖A.run p x i‖ := by
  have h := A.bounds p hx he i
  rw [eval_radius A p hx,run_eq,norm_mul]
  have := norm_nonneg (A.bare p x i)
  constructor <;> nlinarith

end Label
end Hilbert16.Interior.Base

