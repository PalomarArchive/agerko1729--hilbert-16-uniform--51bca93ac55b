module

public import Hilbert16.Flags.WordCut

@[expose] public section

/-!
# Comparing independently grouped expansions

Below a lexicographic cutoff there may be infinitely many
exponents. Keep their actual convergent sum. The positive
tail tends to zero after normalization by the cutoff.
-/

noncomputable section
open Set Function Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {b : E} {F : P → Space E I K → K} {n : ℕ}

def upper (χ : Character n α K) (C : Exponent n → E → K) (a : Exponent n) (y : E) (t : α)
    (e : Exponent n) := if a < e then χ (.ofAdd (e-a)) t * C e y else 0

def lower (χ : Character n α K) (C : Exponent n → E → K) (a : Exponent n) (y : E) (t : α)
    (e : Exponent n) := if e < a then χ (.ofAdd (e-a)) t * C e y else 0

abbrev Array (n : ℕ) (K : Type*) [RCLike K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    (b : E) := Series n (AnalyticGerm K K b)

structure Evaluation (χ : Character n α K) (l : Filter α) (S : Array n K b) (f : E → α → K) where
  coeff : Exponent n → E → K
  analytic : ∀ᶠ y in 𝓝 b, ∀ a, AnalyticAt K (coeff a) y
  formal : ∀ a, AnalyticGerm.of (coeff a) (analytic.self_of_nhds a) = S.coeff a
  limits : ∀ a, ∀ᶠ y in 𝓝 b, ∃ L : α → K,
    (∀ᶠ t in l, HasSum (lower χ coeff a y t) (L t)) ∧
      Tendsto (fun t => χ (.ofAdd (-a)) t * f y t - L t) l (𝓝 (coeff a y))

namespace Expansion
variable (T : Expansion b F) (A : Generators n P I) (χ : Character n α K)
  {l : Filter α} {a : Exponent n} {y : E}

theorem upper_small (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) : Tendsto (fun t => ∑' e, upper χ (T.coeff A) a y t e) l (𝓝 0) := by
  let B := fun e => ∑ u ∈ A.terms e, T.bound u
  have hB : Summable B := (A.group T.summable.hasSum).summable
  have he (e) : Tendsto (fun t => upper χ (T.coeff A) a y t e) l (𝓝 0) := by
    by_cases h : a < e
    · simpa [upper,h] using (hχ _ (sub_pos.mpr h)).mul_const (T.coeff A e y)
    · simpa [upper,h] using (tendsto_const_nhds (x := (0:K)) (f := l))
  have hb : ∀ᶠ t in l, ∀ e, ‖upper χ (T.coeff A) a y t e‖ ≤ B e := by
    filter_upwards [A.uniform_tail χ hχ a T.pos] with t hu e
    by_cases h : a < e
    · rw [upper,ite_eq_left h,coeff,Finset.sum_apply,Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u him => ?_)
      have hi := A.mem_terms.mp him
      rw [norm_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hi ▸ hu u (hi.symm ▸ h)) (norm_nonneg _)).trans
        (T.majorant hy u)
    · rw [upper,ite_eq_right h,norm_zero]
      exact Finset.sum_nonneg fun _ _ => T.nonneg _
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hB he hb

theorem lower_sum {t : α} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    HasSum (lower χ (T.coeff A) a y t)
      (χ (.ofAdd (-a)) t * A.read χ F y t - (T.coeff A a y + ∑' e, upper χ (T.coeff A) a y t e)) := by
  have hh := (T.grouped A χ hy ht).mul_left (χ (.ofAdd (-a)) t)
  simp only [← mul_assoc,shifted_character] at hh
  have hu : Summable (upper χ (T.coeff A) a y t) := by
    apply (hh.summable.indicator (Ioi a)).congr
    intro e
    simp only [indicator_apply,mem_Ioi,upper]
    congr 1
  refine (hh.sub ((hasSum_ite_eq a (T.coeff A a y)).add hu.hasSum)).congr_fun fun e => ?_
  rcases lt_trichotomy e a with h | rfl | h
  · have h₁ : e < a := h
    have h₂ : ¬ a < e := h.not_gt
    simp [lower,upper,h₁,h₂,h.ne]
  · have hh : ¬ e < e := lt_irrefl _
    simp [lower,upper,hh]
  · have h₁ : a < e := h
    have h₂ : ¬ e < a := h.not_gt
    simp [lower,upper,h₁,h₂,h.ne']

def evaluation (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0)) :
    Evaluation χ l (T.array A) (A.read χ F) where
  coeff := T.coeff A
  analytic := by
    filter_upwards [ball_mem_nhds b T.pos] with y hy a
    exact T.analytic A a y hy
  formal _ := rfl
  limits a := by
    filter_upwards [ball_mem_nhds b T.pos] with y hy
    let L := fun t => χ (.ofAdd (-a)) t * A.read χ F y t -
      (T.coeff A a y + ∑' e, upper χ (T.coeff A) a y t e)
    refine ⟨L,?_,?_⟩
    · filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
        (eventually_le_nhds T.pos)] with t ht
      exact T.lower_sum A χ hy ht
    simpa only [L,sub_sub_cancel,add_zero] using (T.upper_small A χ hχ hy (a := a)).const_add (T.coeff A a y)

end Expansion
end Hilbert16.Flags.Generated
