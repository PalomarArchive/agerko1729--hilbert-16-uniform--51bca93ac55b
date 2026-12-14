module

public import Hilbert16.Transfer.Clusters.Guard

@[expose] public section

/-! Factorial bounds for the meromorphic projection to a fixed
cluster, on the disc where all relevant poles are excluded. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Rates
variable {A : ℝ} (R : Rates A)
namespace Guard
variable {R} {H C : ℝ} (G : R.Guard H)

def norming (n : ℕ) := G.bonus^(min n G.N) * (margin A^n/n.factorial)
def constant := G.bonus^G.N

lemma one : 1 ≤ G.constant := one_le_pow₀ G.large

lemma base (n) : margin A^n/n.factorial ≤ G.norming n :=
  le_mul_of_one_le_left (div_nonneg (pow_nonneg (margin_pos _).le _) (by positivity)) (one_le_pow₀ G.large)

lemma upper {M : ℝ} (hM : margin A ≤ M) (n) : G.norming n ≤ G.constant*(M^n/n.factorial) := by
  have hA := margin_pos A
  have hp := G.large
  unfold norming constant
  gcongr
  exact min_le_right _ _

lemma norming_pos (n) : 0 < G.norming n := by
  have := margin_pos A
  exact (lt_of_lt_of_le (by positivity) (G.base n))

lemma step (n : ℕ) : G.norming (n+1) =
    G.norming n * margin A * (if n < G.N then G.bonus else 1) / ((n:ℝ)+1) := by
  simp only [norming,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs with h
  · rw [min_eq_left (by omega),min_eq_left h.le,pow_succ,← div_div]
    ring
  rw [min_eq_right (by omega),min_eq_right (by omega),← div_div]
  ring

variable (hc : ‖c‖ < G.radius)
include hc

lemma nonzero (hl : R.Legal l) (p : Pivot l) (hm : p.low.1 ≤ H) : p.den c ≠ 0 := by
  have h := G.safe hc hl p hm
  intro he
  simp only [he,norm_zero,zero_mul] at h
  linarith [Nat.cast_nonneg (α := ℝ) p.tail.length]

lemma bound_cut (hl : R.Legal l) (p : Pivot l) (hm : p.low.1 ≤ H) {f : List Charge → ℂ}
    (ha : ‖f (p.low::p.tail)‖ ≤ C*G.norming p.tail.length)
    (hb : ‖f (p.high::p.tail)‖ ≤ C*G.norming p.tail.length) :
    ‖p.cut c f‖ ≤ C*G.norming (order l) := by
  have hp := norm_pos_iff.mpr (G.nonzero hc hl p hm)
  have hv := G.safe hc hl p hm
  rw [Pivot.cut,norm_div,div_le_iff₀ hp,show order l = p.tail.length+1 by unfold order; rw [p.length]; omega,G.step]
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans ha)]

omit hc in
lemma low (p : Pivot l) (hk : k ∈ R.cut H) (hm : k.Subperm l) : p.low.1 ≤ H := by
  obtain ⟨hl,_,ht⟩ := (R.mem_cut _ _).mp hk
  obtain ⟨a,ha,he⟩ := hl.key
  exact (p.min a (hm.subset ha)).trans (he.le.trans ht)

theorem project (hl : R.Legal l) (hk : k ∈ R.cut H) :
    AnalyticAt ℂ (fun c => projector k c l) c ∧ ‖projector k c l‖ ≤ (order k).factorial * G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hpos := G.norming_pos (order l)
    by_cases he : k.Subperm l
    swap
    · simp only [projector_zero k _ he,norm_zero]
      exact ⟨analyticAt_const,by positivity⟩
    by_cases hf : Flat l
    · simp only [flat_eq _ _ hf]
      refine ⟨analyticAt_const,?_⟩
      split_ifs with h
      · subst l
        rw [norm_one]
        have hp := (Nat.cast_pos.mpr (order k).factorial_pos : 0 < ((order k).factorial:ℝ))
        have hu := mul_le_mul_of_nonneg_left (G.base (order k)) hp.le
        rw [mul_div_cancel₀ _ hp.ne'] at hu
        exact (one_le_pow₀ (margin_ge A)).trans hu
      rw [norm_zero]; positivity
    let p := pivot hf
    have ha := ih _ (p.short _) (hl.left p)
    have hb := ih _ (p.short _) (hl.right p)
    have hm := low p hk he
    simp only [split_eq _ _ hf]
    refine ⟨(ha.1.sub hb.1).div ((analytic_value p.high _).sub (analytic_value p.low _)) (G.nonzero hc hl p hm),?_⟩
    exact G.bound_cut hc hl p hm ha.2 hb.2

end Guard
end Rates
end Hilbert16.Transfer.Cluster

