module

public import Hilbert16.Reexpansion.Uniform
public import Hilbert16.Elimination.PowerApprox

@[expose] public section

/-!
# Newton correction uniform in the re-expansion depth

The inverse and second derivative bounds are taken on the
reference maps. The radius exponent is determined without
using the required accuracy of the hits.
-/

noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι}

def balls (D : Floor l) (x : ι → E) (a : ℕ) := fun i => closedBall (x i) (D.r i ^ a)

def jac (f : ι → E → E) (q : ι × E) := fderiv ℝ (f q.1) q.2
def inv (f : ι → E → E) (x : ι → E) := Ring.inverse ∘ read (derivative f) x

structure Reference (D : Floor l) (x : ι → E) (a : ℕ) (f : ι → E → E) : Prop where
  unit : ∀ᶠ i in l, IsUnit (fderiv ℝ (f i) (x i))
  loss : D.Moderate (inv f x)
  smooth : ∀ᶠ q in over l (balls D x a), ContDiffAt ℝ 2 (f q.1) q.2
  second : (overFloor D (balls D x a)).Moderate (fun q => iteratedFDeriv ℝ 2 (f q.1) q.2)

structure Trial (D : Floor l) (x : ι → E) (a : ℕ) (f g : ι → E → E) : Prop where
  diff : ∀ᶠ q in over l (balls D x a), DifferentiableAt ℝ (g q.1) q.2
  error : (overFloor D (balls D x a)).Negligible (fun q => jac g q - jac f q)

variable {D : Floor l} {x p : ι → E} {a : ℕ} {f g : ι → E → E}

theorem Reference.radius (h : Reference D x a f) : ∃ N : ℕ, a < N ∧
    ∀ g, Trial D x a f g → ∀ᶠ i in l, Newton (g i) (inv f x i) (x i) (D.r i ^ N) := by
  obtain ⟨b,hb⟩ := h.second.coeff_one
  obtain ⟨c,hc⟩ := h.loss.coeff_one
  refine ⟨a+b+c+1,by omega,fun g hg => ?_⟩
  filter_upwards [D.pos,D.zero.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4)),
    h.unit,hc,over_iff.mp (h.smooth.and hb),over_iff.mp (hg.diff.and (hg.error (c+1)))]
    with i hi ht hu hc hb he
  have hj : Injective (inv f x i) := by
    have hr : LeftInverse (fderiv ℝ (f i) (x i)) (inv f x i) :=
      fun v => congrArg (fun J : E →L[ℝ] E => J v) (Ring.mul_inverse_cancel _ hu)
    exact hr.injective
  have hs : closedBall (x i) (D.r i ^ (a+b+c+1)) ⊆ balls D x a i :=
    closedBall_subset_closedBall (pow_le_pow_of_le_one hi.le (by linarith) (by omega))
  exact newton_nat (b := b) (c := c) (N := a+b+c+1) hi ht (by omega) hj
    (Ring.inverse_mul_cancel _ hu) hc (fun y hy => hb y (hs hy)) (fun y hy => he y (hs hy))

def cost (A : ι → E →L[ℝ] E) (g : ι → E → E) (x p : ι → E) :=
  fun i => ‖A i (p i - g i (x i))‖

theorem cost_bound {A : ι → E →L[ℝ] E} (h : D.Moderate A)
    (he : D.Negligible (fun i => p i - g i (x i))) : D.Negligible (cost A g x p) := by
  apply he.product h
  exact Eventually.of_forall fun i => by
    rw [cost,norm_norm]
    exact ((A i).le_opNorm _).trans_eq (mul_comm _ _)

theorem negligible_half {v : ι → ℝ} (h : D.Negligible v) (k : ℕ) :
    ∀ᶠ i in l, v i < D.r i ^ k / 2 := by
  filter_upwards [h (k+1),D.pos,D.zero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))]
    with i he hi ht
  rw [pow_succ] at he
  refine ((le_abs_self _).trans he).trans_lt ?_
  rw [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hi k)

/-- The same corrected inputs work simultaneously for all
orders in the filter sense. -/
theorem solve [CompleteSpace E] {N : ℕ} {A : ι → E →L[ℝ] E}
    (h : ∀ᶠ i in l, Newton (g i) (A i) (x i) (D.r i ^ N))
    (he : D.Negligible (cost A g x p)) :
    ∃ y : ι → E, D.Negligible (fun i => y i - x i) ∧ ∀ᶠ i in l,
      y i ∈ ball (x i) (D.r i ^ N) ∧ g i (y i) = p i ∧ dist (y i) (x i) ≤ 2 * cost A g x p i := by
  classical
  let Q := fun i v => v ∈ ball (x i) (D.r i ^ N) ∧ g i v = p i ∧ dist v (x i) ≤ 2 * cost A g x p i
  have hs : ∀ᶠ i in l, ∃ v, Q i v := (h.and (negligible_half he N)).mono fun i hi => hi.1.solve hi.2
  let y := fun i => Classical.epsilon (Q i)
  have hy : ∀ᶠ i in l, Q i (y i) := hs.mono fun _ hi => Classical.epsilon_spec hi
  refine ⟨y,fun k => ?_,hy⟩
  filter_upwards [hy,negligible_half he k] with i hi hk
  rw [← dist_eq_norm]
  exact hi.2.2.trans (by linarith)

end Hilbert16.Reexpansion
