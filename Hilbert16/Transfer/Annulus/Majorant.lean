module

public import Hilbert16.Transfer.Annulus.Cost

@[expose] public section

/-! Uniform Taylor loss independent of common charge. Factorial
gain pays for the repeated state derivatives, and the number
of steps without that gain is bounded at each fixed charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)

def rank (k : ℕ) (p : Path I) := 2*(min (orders p) (4*k)+drops p)
def major (p : Path I) (k : ℕ) (x : ℝ) :=
  L.scale^p.length*x^(rank k p)*(x^(orders p)/(orders p).factorial)

lemma major_pos (k : ℕ) (hx : 1 ≤ x) : 0 ≤ L.major p k x := by have := L.scales.1; unfold major; positivity
lemma major_mono (k : ℕ) (hx : 1 ≤ x) (ht : x ≤ t) : L.major p k x ≤ L.major p k t := by
  have := L.scales.1; have := hx.trans ht
  unfold major; gcongr

lemma major_up (k : ℕ) (hl : L.legal p u) (hk : (L.next p u).common ≤ k) :
    L.costAt p u * L.major p k (L.length ((u,o)::p)) ≤ L.major ((u,o)::p) k (L.length ((u,o)::p)) := by
  let x := L.length ((u,o)::p)
  have hx := L.length_one ((u,o)::p)
  have hp := L.major_pos p k hx
  cases u with
  | bend =>
    refine (mul_le_mul_of_nonneg_right (L.bend_cost p hl) hp).trans_eq ?_
    simp only [major,rank,drops,orders,List.length_cons,pow_succ]
    ring
  | lower =>
    refine (mul_le_mul_of_nonneg_right (L.basic_cost p .lower o (L.low_mult p)) hp).trans_eq ?_
    rw [major,major,show rank k ((.lower,o)::p)=rank k p+2 by simp only [rank,drops,orders]; omega]
    simp only [orders,List.length_cons,pow_succ]; ring
  | add i =>
    have he (j : ℕ) (hh : rank k ((.add i,o)::p)=rank k p+j) :
        L.scale*x^j*(x/(orders p+1))*L.major p k x = L.major ((.add i,o)::p) k x := by
      simp only [major,hh,orders,List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        pow_succ,pow_add,div_eq_mul_inv,mul_inv_rev]
      ring
    by_cases hn : 4*k < orders p+1
    · have hr := he 0 (by simp only [rank,orders,drops]; omega)
      rw [pow_zero,mul_one] at hr
      exact (mul_le_mul_of_nonneg_right (L.big_cost p o i k hk hn) hp).trans_eq hr
    have hr := he 2 (by simp only [rank,orders,drops]; omega)
    have hb : 1 ≤ x/(orders p+1) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      have ht := L.length_up p (.add i) o
      have hv := Nat.cast_le (α:=ℝ).mpr (L.counts p).1
      unfold x length at ht ⊢
      linarith
    have hc := L.basic_cost p (.add i) o (L.add_mult p i)
    have hs := L.scales.1
    exact (mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (by positivity) hb)) hp).trans_eq hr

lemma majorant (k : ℕ) (h : L.Good p) (hk : (L.level p).common ≤ k) :
    L.amount p ≤ L.major p k (L.length p) := by
  induction p with
  | nil => simp [amount,major,orders,rank,drops]
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    have ht := (L.level p).common_plus (L.gain (L.level p) u)
    have hq := ih h.1 ((Nat.le_add_right _ _).trans (ht.trans hk))
    rw [amount]
    exact (mul_le_mul_of_nonneg_left (hq.trans (L.major_mono p k (L.length_one _) (L.length_up _ _ _)))
      (L.costAt_nonneg _ _)).trans (L.major_up p u o k h.2.1 hk)

def overhead (k : ℕ) := Real.exp 2 * (10*k).factorial
lemma overhead_pos (k : ℕ) : 0 < overhead k := by unfold overhead; positivity

theorem uniform (k : ℕ) (h : L.Good p) (hk : (L.level p).common ≤ k) :
    L.amount p ≤ overhead k * Real.exp ((L.scale+2)*L.extent p) := by
  let x := L.length p
  have hx : 1 ≤ x := L.length_one _
  have hs := L.scales.1
  have ha : L.scale^p.length ≤ Real.exp (L.scale*(L.extent p:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    exact (pow_le_pow_right₀ hs (L.size p).2.2).trans
      (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp L.scale]) _)
  have hb : x^rank k p ≤ Real.exp x * (10*k).factorial := by
    refine (pow_le_pow_right₀ hx (show rank k p ≤ 10*k by unfold rank; have := L.finite_budget p h k hk; omega)).trans ?_
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by linarith) _)
  refine (L.majorant p k h hk).trans ?_
  change L.scale^p.length*x^rank k p*(x^orders p/(orders p).factorial) ≤ _
  calc
    _ ≤ Real.exp (L.scale*L.extent p) * (Real.exp x * (10*k).factorial) * Real.exp x :=
      mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
        (Real.pow_div_factorial_le_exp _ (by linarith) _) (by positivity) (by positivity)
    _ = _ := by
      unfold overhead
      rw [show (L.scale+2)*(L.extent p:ℝ) = L.scale*L.extent p + x + x - 2 by unfold x length; ring,
        Real.exp_sub,Real.exp_add,Real.exp_add]
      field_simp

end Law
end Hilbert16.Transfer.Sector.Annulus
