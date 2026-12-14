module

public import Hilbert16.Reexpansion.Depth
public import Hilbert16.Flags.TaylorWords
public import Hilbert16.Flags.Promotion

@[expose] public section

/-!
# The Taylor order and the cost per derivative

Charging a fixed loss per derivative lets the power of
a pivot be estimated with a slope independent of the
number of factors. The loss is discharged at the requested
finite derivative order.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Implicit Flags Elimination
variable {ι : Type*} {l : Filter ι} (D : Floor l) {U : ι → ℝ}
variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {f : X → E} {p : X → ℝ} {a b t : ℝ} {k : ℕ}

def clock := fun i => -Real.log (D.r i)

theorem time : Tendsto (clock D) l atTop :=
  Flags.negative_log_grows D.zero (D.pos.mono fun _ hi => hi.ne')

theorem weight (n : ℕ) : ∀ᶠ i in l, Real.exp (-(n:ℝ)*clock D i) = D.r i ^ n := by
  filter_upwards [D.pos] with i hi
  rw [clock,neg_mul_neg,Real.exp_nat_mul,Real.exp_log hi]

omit [NormedSpace ℝ E] in
theorem increasing {v : ℕ × ι → E} {e : ℕ → ℝ} (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, Rate l (clock D) (e n) (fun i => v (n,i))) :
    (lifts D).Negligible v := by
  intro k
  apply (at_depth l).mpr
  filter_upwards [h,he.eventually_gt_atTop (k:ℝ)] with n hn he
  filter_upwards [hn k he,weight D k] with i hi hw
  exact hi.trans_eq hw

omit [NormedSpace ℝ E] in
theorem decreasing {v : ℕ × ι → E} (h : ∀ᶠ n in atTop, Rate l (clock D) a (fun i => v (n,i))) :
    (lifts D).Moderate v := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-a)
  refine ⟨k,1,one_pos,(at_depth l).mpr ?_⟩
  filter_upwards [h] with n hn
  filter_upwards [hn (-k:ℝ) (by linarith),weight D k] with i hi hw
  change ‖v (n,i)‖ * D.r i^k ≤ 1
  rw [← hw]
  refine (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_neg,neg_mul,add_neg_cancel,Real.exp_zero]

theorem discharge (h : JetRate l U x t k a f) (ht : 0 ≤ t) : JetRate l U x 0 k (a-k*t) f := by
  induction k generalizing E a with
  | zero => simpa only [Nat.cast_zero,zero_mul,sub_zero,JetRate] using h
  | succ k ih =>
    refine ⟨h.1.weaken (sub_le_self _ (by positivity)),h.2.1,?_⟩
    rw [sub_zero,show a-↑(k+1)*t = (a-t)-k*t by push_cast; ring]
    exact ih h.2.2

theorem charge (hb : JetRate l U x 0 k b f) (ha : Rate l U a (f ∘ x)) (ht : 0 ≤ t)
    (hc : a - t ≤ b) : JetRate l U x t k a f := by
  cases k with
  | zero => exact ha
  | succ k => exact ⟨ha,hb.2.1,(hb.2.2.charge ht).weaken (by linarith)⟩

theorem power (hU : Tendsto U l atTop) (h : JetRate l U x t k a p) (n : ℕ) :
    JetRate l U x t k ((n:ℝ)*a) (p^n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact JetRate.const hU 1
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.bilin h hU (ContinuousLinearMap.mul ℝ ℝ)

theorem leading_factor (hU : Tendsto U l atTop) (hp : JetRate l U x t k a p)
    (hf : JetRate l U x 0 k b f) (ht : 0 ≤ t) (n : ℕ) :
    JetRate l U x 0 k ((n:ℝ)*a+b-k*t) (fun q => p q ^ n • f q) :=
  discharge ((power hU hp n).bilin (hf.charge ht) hU (ContinuousLinearMap.lsmul ℝ ℝ)) ht

end Hilbert16.Reexpansion
