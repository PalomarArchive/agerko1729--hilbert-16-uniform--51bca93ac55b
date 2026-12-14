module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Quantitative real-variable estimates for §5. Polylogarithmic losses in the
first two derivatives can be absorbed into the eighth root of the scale. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma difference_le {f g f' g' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc u v, f' x ≤ C * g' x) :
    f v - f u ≤ C * (g v - g u) := by
  have hd (x : ℝ) (hx : x ∈ Icc u v) : HasDerivAt (fun t => C * g t - f t)
      (C * g' x - f' x) x := ((hg x hx).const_mul C).sub (hf x hx)
  have hm : MonotoneOn (fun t => C * g t - f t) (Icc u v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (h x (interior_subset hx)))
  have := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  dsimp only at this
  linarith

lemma abs_difference_le {f f' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc u v, |f' x| ≤ C) : |f v - f u| ≤ C * (v - u) := by
  have h₁ := difference_le (g := id) (g' := fun _ => 1) (C := C) huv hf
    (fun x _ => hasDerivAt_id x) (fun x hx => by simpa using (abs_le.mp (h x hx)).2)
  have h₂ := difference_le (g := id) (g' := fun _ => 1) (C := C) huv
    (f := -f) (f' := -f') (fun x hx => (hf x hx).neg)
    (fun x _ => hasDerivAt_id x) (fun x hx => by simpa using neg_le.mp (abs_le.mp (h x hx)).1)
  exact abs_le.mpr ⟨by dsimp at h₂; linarith, h₁⟩

def eighth (x : ℝ) := x ^ (1 / 8 : ℝ)

lemma pow_nine_eighths {x : ℝ} (h : 0 < x) : x ^ (9 / 8 : ℝ) = x * eighth x := by
  rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add h, Real.rpow_one]
  rfl

lemma eighth_le_sqrt {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (hh : x ≤ X ^ 4) :
    eighth x ≤ Real.sqrt X := by
  unfold eighth
  refine (Real.rpow_le_rpow hx hh (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hX, Real.sqrt_eq_rpow]
  norm_num

/-- One positive log-scale or gap on a convex portion of the forward ray. The
constants and derivative orders are independent of the portion of the path. -/
structure Rate (S : Set ℝ) where
  val : ℝ → ℝ
  speed : ℝ → ℝ
  acc : ℝ → ℝ
  first : ∀ x ∈ S, HasDerivAt val (speed x) x
  second : ∀ x ∈ S, HasDerivAt speed (acc x) x
  large : ∀ x ∈ S, 16 ≤ val x
  lower : ∀ x ∈ S, val x / 2 ≤ speed x
  upper : ∀ x ∈ S, speed x ≤ val x ^ (9 / 8 : ℝ)
  acceleration : ∀ x ∈ S, |acc x| ≤ val x ^ (9 / 8 : ℝ)

namespace Rate
variable {S : Set ℝ} (g : Rate S) {u v x : ℝ}

lemma pos (hx : x ∈ S) : 0 < g.val x := by linarith [g.large x hx]
lemma fast (hx : x ∈ S) : 1 ≤ g.speed x := by linarith [g.large x hx, g.lower x hx]
lemma speed_pos (hx : x ∈ S) : 0 < g.speed x := zero_lt_one.trans_le (g.fast hx)

lemma upper_sq (hx : x ∈ S) : g.speed x ≤ g.val x ^ 2 := by
  refine (g.upper x hx).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [g.large x hx]) (by norm_num)

lemma acc_speed (hx : x ∈ S) : |g.acc x / g.speed x| ≤ 2 * eighth (g.val x) := by
  rw [abs_div, abs_of_pos (g.speed_pos hx), div_le_iff₀ (g.speed_pos hx)]
  refine (g.acceleration x hx).trans ?_
  rw [pow_nine_eighths (g.pos hx)]
  have h : 0 ≤ eighth (g.val x) := Real.rpow_nonneg (g.pos hx).le _
  linarith [mul_le_mul_of_nonneg_right (g.lower x hx) h]

lemma mono (hs : Convex ℝ S) : MonotoneOn g.val S :=
  (strictMonoOn_of_deriv_pos hs (fun x hx => (g.first x hx).continuousAt.continuousWithinAt)
    (fun x hx => (g.first x (interior_subset hx)).deriv.symm ▸ g.speed_pos (interior_subset hx))).monotoneOn

def weight (x : ℝ) := Real.exp (g.val x) / g.speed x

lemma weight_pos (hx : x ∈ S) : 0 < g.weight x := div_pos (Real.exp_pos _) (g.speed_pos hx)

lemma weight_eq (hx : x ∈ S) : g.weight x = Real.exp (g.val x - Real.log (g.speed x)) := by
  rw [Real.exp_sub, Real.exp_log (g.speed_pos hx), weight]

lemma weight_mono (hs : Convex ℝ S) : MonotoneOn g.weight S := by
  have hd (x) (hx : x ∈ S) : HasDerivAt (fun u => g.val u - Real.log (g.speed u))
      (g.speed x - g.acc x / g.speed x) x :=
    (g.first x hx).sub ((g.second x hx).log (g.speed_pos hx).ne')
  have hp (x) (hx : x ∈ S) : g.acc x / g.speed x ≤ g.speed x := by
    have h := g.large x hx
    have hsq := Real.sq_sqrt (g.pos hx).le
    have he : eighth (g.val x) ≤ Real.sqrt (g.val x) :=
      eighth_le_sqrt (g.pos hx).le (g.pos hx).le (le_self_pow₀ (by linarith) (by norm_num))
    have hl : 4 ≤ Real.sqrt (g.val x) := by nlinarith [Real.sqrt_nonneg (g.val x)]
    nlinarith [g.acc_speed hx, le_abs_self (g.acc x / g.speed x), g.lower x hx]
  have hm : MonotoneOn (fun u => g.val u - Real.log (g.speed u)) S :=
    monotoneOn_of_deriv_nonneg hs (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (hp x (interior_subset hx)))
  intro u hu v hv huv
  rw [g.weight_eq hu, g.weight_eq hv, Real.exp_le_exp]
  exact hm hu hv huv

end Rate
end Hilbert16.Defects
