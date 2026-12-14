module

public import Hilbert16.Transfer.Sector.Recovery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! Taylor expansion in the attenuated initial condition. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}

lemma taylor (n : ℕ) (hx : ‖x‖ ≤ 1/2) :
    ‖Complex.log (1+x)-Complex.logTaylor (n+1) x‖ ≤ 2*‖x‖^(n+1) := by
  have hi : (1-‖x‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have ht : 0 < 1-‖x‖ := by linarith
  exact ((Complex.norm_log_sub_logTaylor_le n (by linarith)).trans
    (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))).trans
    ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (mul_comm _ _))

lemma sum {ι : Type} (S : Finset ι) {u : ι → ℂ → ℂ} (hu : ∀ i∈S,ContinuousOn (u i) rim) :
    integral (fun z => ∑ i∈S,u i z)=∑ i∈S,integral (u i) := by
  unfold integral
  rw [circleIntegral.integral_fun_sum (fun i hi => (hu i hi).circleIntegrable (by norm_num)),
    Finset.mul_sum,Finset.sum_neg_distrib]

def term (f : ℂ → ℂ) (a : ℂ) (j : ℕ) (z : ℂ) :=
  if j=0 then trace f 0 z else (-1:ℂ)^(j+1)*(-a/f z)^j/j

def poly (f : ℂ → ℂ) (x a : ℂ) (n : ℕ) (z : ℂ) :=
  ∑ j∈Finset.range (n+1),x^j*term f a j z

lemma poly_eq (n : ℕ) : poly f x a n z = trace f 0 z + Complex.logTaylor (n+1) (-(x*a)/f z) := by
  unfold poly Complex.logTaylor
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ (n+1)]
    simp only [term,Nat.succ_ne_zero,↓reduceIte]
    rw [show -(x*a)/f z=x*(-a/f z) by ring,mul_pow]
    ring

namespace Near
variable (h : Near f)
include h

lemma term_cont (j : ℕ) : ContinuousOn (term f a j) rim := by
  unfold term
  split_ifs
  · exact h.cont (by simp)
  have hd : ContinuousOn f rim := fun z hz => (h.hol z (rim_size hz)).continuousAt.continuousWithinAt
  have he : ∀ z∈rim,f z ≠ 0 := fun z hz => norm_pos_iff.mp (by linarith [h.rim_far hz])
  exact (continuousOn_const.mul ((continuousOn_const.div hd he).pow _)).div_const _

lemma error (n : ℕ) (ha : ‖x*a‖ ≤ 1/6) (hz : z ∈ rim) :
    ‖trace f (x*a) z-poly f x a n z‖ ≤ 2*(3*‖x*a‖)^(n+1) := by
  let t := -(x*a)/f z
  have hf := h.rim_far hz
  have hp : 0 < ‖f z‖ := by linarith
  have ht : ‖t‖ ≤ 3*‖x*a‖ := by
    rw [show ‖t‖=‖x*a‖/‖f z‖ by unfold t; rw [norm_div,norm_neg],div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hf (norm_nonneg (x*a)),norm_nonneg (x*a)]
  have hn : ‖t‖ ≤ 1/2 := by linarith
  have hl := (h.near (a:=0) (by simp) hz).trans_lt (by norm_num : (1/2:ℝ) < 1)
  have hr : ‖1+t-1‖ < 1 := by rw [add_sub_cancel_left]; linarith
  rw [poly_eq,trace,show (f z-x*a)/z=((f z-0)/z)*(1+t) by unfold t; field_simp [norm_pos_iff.mp hp,rim_ne hz]; ring,
    log_product hl hr,← trace,add_sub_add_left_eq_sub]
  exact (taylor n hn).trans (by gcongr)

theorem cut (n : ℕ) (ha : ‖x*a‖ ≤ 1/6) :
    ‖solve f (x*a) - ∑ j∈Finset.range (n+1),x^j*integral (term f a j)‖ ≤ (3*‖x*a‖)^(n+1) := by
  have hj (j) : ContinuousOn (fun z => x^j * term f a j z) rim := continuousOn_const.mul (h.term_cont j)
  have he : integral (poly f x a n) = ∑ j∈Finset.range (n+1),x^j*integral (term f a j) := by
    unfold poly
    rw [sum _ (fun i _ => hj i)]
    simp only [mul]
  have hp : ContinuousOn (poly f x a n) rim := continuousOn_finsetSum _ (fun i _ => hj i)
  rw [solve,← he,← sub (h.cont ha) hp]
  exact (bound (fun _ hz => h.error n ha hz)).trans_eq (by ring)

end Near
end Hilbert16.Transfer.Sector.LogCircle
