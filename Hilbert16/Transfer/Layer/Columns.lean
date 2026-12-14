module

public import Hilbert16.Transfer.Layer.Endpoint

@[expose] public section

/-! Taylor expansion in the two small layer variables,
grouped by total degree. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
open Slow (Family)
open Slow.Taylor

namespace Columns
variable {J : Set Y} (F : Family (ext J)) {y : Y} {z w q : ℂ}

def columns : One.Columns Y :=
  fun v i k y => term (fun z => F.coeff (v-i) k (y,z)) i

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma mem (hy : y ∈ J) (hz : ‖z‖ ≤ 1) : (y,z) ∈ ext J := ⟨hy,mem_closedBall_zero_iff.mpr hz⟩

lemma analytic (v i k : ℕ) : AnalyticOnNhd ℂ (columns F v i k) J := fun _ hy =>
  hol (F.coeff_hol (mem hy (by norm_num)) (v-i) k) i

lemma bound (v i k : ℕ) (hy : y ∈ J) :
    ‖columns F v i k y‖ ≤ Gevrey.major F.pref F.base k := by
  have h : Disc (fun z => F.coeff (v-i) k (y,z)) 1 (Gevrey.major F.pref F.base k) :=
    ⟨by norm_num,fun _ hz => (F.coeff_hol (mem hy hz) _ _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun _ hz => F.coeff_bound (mem hy hz) _ _⟩
  simpa [columns] using h.coefficient i

lemma disc (hy : y ∈ J) {k j : ℕ} (hk : k ≤ j) (m : ℕ) :
    Disc (fun u => F.coeff m k (y,u)) 1 (F.M*F.scale j^k) := by
  refine ⟨by norm_num,fun _ hz => (F.coeff_hol (mem hy hz) _ _).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
    fun _ hz => ?_⟩
  simpa [Family.coeff] using (F.phase (mem hy hz) hk).coefficient m

def part (j K : ℕ) (y : Y) (q z w : ℂ) := ∑ m ∈ Finset.range (K+1),
  z^m * ∑ k ∈ Finset.range (j+1), expand (fun u => F.coeff m k (y,u)) (K+1-m) (q*z)*w^k

lemma diagonal (f : ℕ → ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ i ∈ Finset.range (n-m), f m i =
    ∑ v ∈ Finset.range n, ∑ i ∈ Finset.range (v+1), f (v-i) i := by
  rw [← Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_range_reflect (fun i => f i (v-i))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by simpa using hi)]

lemma part_eq (j K : ℕ) (y : Y) (q z w : ℂ) :
    part F j K y q z w = ∑ v ∈ Finset.range (K+1),
      z^v * ∑ i ∈ Finset.range (v+1), q^i * ∑ k ∈ Finset.range (j+1), columns F v i k y * w^k := by
  let A := fun m i => ∑ k ∈ Finset.range (j+1), z^m * (term (fun u => F.coeff m k (y,u)) i * (q*z)^i*w^k)
  have he : part F j K y q z w = ∑ m ∈ Finset.range (K+1), ∑ i ∈ Finset.range (K+1-m), A m i := by
    unfold part expand A
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  rw [he,diagonal]
  simp only [columns,A,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow,show z^v=z^(v-i)*z^i by rw [← pow_add,Nat.sub_add_cancel (by simpa using hi)]]
  ring

theorem frozen {X : Type*} (Q : X → ℂ) (u : X → Y) (K : ℕ) (a : ℝ) (x : X) :
    One.rows 1 Q (One.frozen a Q (fun v i k x => columns F v i k (u x))) K x =
      part F ⌊a*‖Q x‖⌋₊ K (u x) (Q x) (Complex.exp (-Q x)) (Q x)⁻¹ := by
  rw [part_eq]
  simp only [One.rows,One.row,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul_one,Expansion.weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul,mul_neg]
  simp only [One.frozen,One.Cutoff.frozen,One.Cutoff.term,Gevrey.sum,div_eq_mul_inv,inv_pow]

end Columns
end Hilbert16.Transfer.Layer

