module

public import Hilbert16.Transfer.Layer.Columns

@[expose] public section

/-! Triangular phase truncation. The error carries at most a
polynomial in the rate modulus at each fixed phase order. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
open Slow (Family)
open Slow.Taylor

namespace Columns
variable {J : Set Y} (F : Family (ext J)) {y : Y} {z w q : ℂ}

private lemma power_bound {m K : ℕ} (hm : m ≤ K) :
    ‖z‖^m*‖q*z‖^(K-m) ≤ (1+‖q‖)^K*‖z‖^K := by
  rw [norm_mul,mul_pow,mul_left_comm,← pow_add,Nat.add_sub_of_le hm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg q]) (Nat.sub_le _ _))

lemma truncated (hy : y ∈ J) (hq : ‖q*z‖ ≤ 1/2) {j : ℕ} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.sum j K (y,q*z) z w - part F j K y q z w‖ ≤
      4*F.M*((K:ℝ)+1)*(1+‖q‖)^(K+1)*‖z‖^(K+1) := by
  let B := (1+‖q‖)^(K+1)*‖z‖^(K+1)
  have hp := F.nonneg
  have hs := F.scale_pos j
  have hb : 0 ≤ B := by unfold B; positivity
  have ht (m : ℕ) (hm : m ∈ Finset.range (K+1)) (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      ‖z^m*(F.coeff m k (y,q*z)*w^k)-
        z^m*(expand (fun u => F.coeff m k (y,u)) (K+1-m) (q*z)*w^k)‖ ≤
        2*F.M*B*(1/2:ℝ)^k := by
    have he := (disc F hy (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) m).truncate
      (z := q*z) (by simpa using hq) (K+1-m)
    rw [div_one] at he
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,norm_pow,norm_pow]
    have hv : ‖z‖^m*‖q*z‖^(K+1-m) ≤ B := power_bound (Finset.mem_range.mp hm).le
    calc
      _ ≤ ‖z‖^m * ((2*(F.M*F.scale j^k)*‖q*z‖^(K+1-m))*‖w‖^k) := by gcongr
      _ = (2*F.M*(‖z‖^m*‖q*z‖^(K+1-m)))*(F.scale j*‖w‖)^k := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [F.sum_eq,part,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (K+1), 4*F.M*B := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (ht m hm)).trans ?_)
      rw [← Finset.mul_sum]
      have hv : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
        convert hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num) using 1
        norm_num
      exact (mul_le_mul_of_nonneg_left ((hv.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hv.tsum_eq)
        (by positivity)).trans_eq (by ring)
    _ = _ := by simp [B]; ring

theorem approximate (hy : y ∈ J) (hz : ‖z‖ ≤ 1/2) (hq : ‖q*z‖ ≤ 1/2)
    {j : ℕ} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.read j (((y,q*z),z),w)-part F j K y q z w‖ ≤
      2*F.M*(1/2:ℝ)^(j+1)+4*F.M*((K:ℝ)+2)*(1+‖q‖)^(K+1)*‖z‖^(K+1) := by
  have ht := F.approximate (mem hy (hq.trans (by norm_num))) hz hw K
  have hp := F.nonneg
  have hs := F.scale_pos j
  have he : 2*F.M*(F.scale j*‖w‖)^(j+1) ≤ 2*F.M*(1/2:ℝ)^(j+1) := by gcongr
  have h₁ : 1 ≤ (1+‖q‖)^(K+1) := one_le_pow₀ (by linarith [norm_nonneg q])
  have h₂ := le_mul_of_one_le_left (show 0 ≤ 4*F.M*‖z‖^(K+1) by positivity) h₁
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht (truncated F hy hq hw K))).trans
    (by linarith)

end Columns
end Hilbert16.Transfer.Layer

