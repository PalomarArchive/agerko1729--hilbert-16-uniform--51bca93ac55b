module

public import Hilbert16.Interior.Residual
public import Hilbert16.Interior.Anchored

@[expose] public section

/-!
# Endpoint layers affine in two independent clocks (§13.2.3)

Time and state weights include the fixed sign of the
decaying end and the choice of state orientation.
The two-clock field never divides by the length.
-/

namespace Hilbert16.Interior.TwoClock

open Dulac Set Filter Function
open scoped Topology

noncomputable section

structure Rates (n : ℕ) where
  left : Fin n → Bool
  α : Fin n → ℝ
  β : Fin n → ℝ

namespace Rates

variable {n : ℕ} (T : Rates n)

def speed (v : Plane) (i : Fin n) := T.α i*v.1 + T.β i*v.2

def val (a : Amplitudes n) (v : Plane) (t : ℝ) (i : Fin n) :=
  a i * layer (T.left i) 1 (T.speed v i) t

def physical (a : Amplitudes n) (k t : ℝ) (i : Fin n) :=
  a i * wave (T.left i) (T.α i+T.β i*k) t

def coeff (a : Amplitudes n) (k : ℝ) (v : Plane) (i : Fin n) :=
  T.physical a k (peak (T.left i) v) i

theorem identity (a : Amplitudes n) (k x y s : ℝ) :
    T.val (T.coeff a k (x,y)) (y-x,k*(y-x)) s = T.physical a k (x+(y-x)*s) := by
  funext i
  have he : T.speed (y-x,k*(y-x)) i = (T.α i+T.β i*k)*(y-x) := by unfold speed; ring
  simp only [val,coeff,physical,wave_layer,show x+(y-x) = y by ring,he,layer,one_mul,mul_assoc]

theorem coeff_bound {a : Amplitudes n} {k x y d : ℝ}
    (hx : ‖T.physical a k x‖ < d) (hy : ‖T.physical a k y‖ < d) : ‖T.coeff a k (x,y)‖ < d := by
  refine (pi_norm_lt_iff ((norm_nonneg _).trans_lt hx)).mpr fun i => ?_
  unfold coeff peak
  split
  · exact (norm_le_pi_norm _ i).trans_lt hx
  exact (norm_le_pi_norm _ i).trans_lt hy

theorem norm_bound {a : Amplitudes n} {v : Plane} {t : ℝ} (ht : t ∈ Time)
    (h : ∀ i, 0 ≤ T.speed v i) : ‖T.val a v t‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,val,abs_mul,abs_of_pos (layer_positive ..)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ zero_le_one (h i) ht)).trans
    (norm_le_pi_norm a i)

theorem fast_bound {a : Amplitudes n} {v : Plane} {t d r : ℝ} (ht : t ∈ Time)
    (ha : ‖a‖ ≤ d) (i : Fin n) (h : r*v.1 ≤ T.speed v i) :
    |T.val a v t i| ≤ d*layer (T.left i) r v.1 t := by
  have hside : 0 ≤ side (T.left i) t := by cases T.left i <;> simp [side,ht.1,ht.2]
  have hgap : layer (T.left i) 1 (T.speed v i) t ≤ layer (T.left i) r v.1 t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using neg_le_neg h) hside)
  rw [val,abs_mul,abs_of_pos (layer_positive ..)]
  exact mul_le_mul ((norm_le_pi_norm a i).trans ha) hgap (layer_positive ..).le ((norm_nonneg _).trans ha)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

theorem analytic_speed (v : Plane) (i : Fin n) : AnalyticAt ℝ (fun x => T.speed x i) v :=
  (analyticAt_const.mul analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)

theorem analytic_val {a : P → Amplitudes n} {v : P → Plane} {t : P → ℝ}
    (ha : AnalyticAt ℝ a p) (hv : AnalyticAt ℝ v p) (ht : AnalyticAt ℝ t p) :
    AnalyticAt ℝ (fun w => T.val (a w) (v w) (t w)) p :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha i).mul
    (analytic_layer _ _ ((T.analytic_speed _ i).comp hv) ht)

theorem analytic_coeff {a : P → Amplitudes n} {v : P → Plane} {k : P → ℝ}
    (ha : AnalyticAt ℝ a p) (hv : AnalyticAt ℝ v p) (hk : AnalyticAt ℝ k p) :
    AnalyticAt ℝ (fun w => T.coeff (a w) (k w) (v w)) p := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hr : AnalyticAt ℝ (fun w => T.α i+T.β i*k w) p := analyticAt_const.add (analyticAt_const.mul hk)
  have ht : AnalyticAt ℝ (fun w => rate (T.left i) (T.α i+T.β i*k w)) p := by
    cases T.left i
    · exact hr
    exact hr.neg
  exact (analyticAt_pi_iff.mp ha i).mul (ht.mul ((analytic_peak _ _).comp hv)).rexp'

end Rates
end
end Hilbert16.Interior.TwoClock
