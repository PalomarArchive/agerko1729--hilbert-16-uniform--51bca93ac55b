module

public import Hilbert16.Transfer.Sector.Merge

@[expose] public section

/-! Convolution and exact finite remainder identities. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


lemma sum_half (n : ℕ) : (∑ i ∈ Finset.range n,(1/2:ℝ)^i) ≤ 2 := by
  have h : HasSum (fun i : ℕ => (1/2:ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq

lemma split_sum {V : ℕ → ℂ} {i j : ℕ} (h : i ≤ j+1) (hM : 0 ≤ M)
    (hv : ∀ n < i, ‖V n‖ ≤ M*((1/2:ℝ)^n+(1/2:ℝ)^(j-n))) :
    ‖∑ n ∈ Finset.range i,V n‖ ≤ 4*M := by
  have ha : (∑ n ∈ Finset.range (j+1),(1/2:ℝ)^(j-n)) ≤ 2 := by
    simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun n => (1/2:ℝ)^n) (j+1)).le.trans (sum_half _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn => hv n (Finset.mem_range.mp hn))).trans ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by positivity)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by linarith [sum_half (j+1)]) hM

namespace Kernel
variable (F G)

def times : Kernel := ⟨F.funOf*G.funOf,fun j => ∑ i ∈ Finset.range (j+1), F.coeff i*G.coeff (j-i)⟩

lemma term_times (s r : ℝ) (j : ℕ) (z : ℂ) :
    (F.times G).term (s+r) j z = ∑ i ∈ Finset.range (j+1),F.term s i z * G.term r (j-i) z := by
  unfold term times
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_mul_mul_comm (F.coeff _),← power_add,Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  congr 2; ring

lemma error_times (s r : ℝ) (j : ℕ) (z : ℂ) :
    (F.times G).error (s+r) j z = F.error s j z * G.funOf z +
      ∑ i ∈ Finset.range j,F.term s i z * G.error r (j-i) z := by
  induction j with
  | zero => simp [times]
  | succ j ih =>
    have hh : (∑ i ∈ Finset.range j,F.term s i z * G.error r (j+1-i) z) =
        (∑ i ∈ Finset.range j,F.term s i z * G.error r (j-i) z) -
          ∑ i ∈ Finset.range j,F.term s i z * G.term r (j-i) z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show j+1-i=(j-i)+1 by have := Finset.mem_range.mp hi; omega,error_succ,mul_sub]
    rw [error_succ,ih,term_times,error_succ,Finset.sum_range_succ,Finset.sum_range_succ,hh,
      Nat.sub_self,Nat.add_sub_cancel_left,show G.error r 1 z = G.funOf z-G.term r 0 z by rw [error_succ,error_zero]]
    ring

end Kernel
end Hilbert16.Transfer.Sector

