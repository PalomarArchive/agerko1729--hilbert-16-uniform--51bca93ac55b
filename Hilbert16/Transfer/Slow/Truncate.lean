module

public import Hilbert16.Transfer.Slow.Family
public import Hilbert16.Transfer.Gevrey.Bounds

@[expose] public section

/-! A single family of Gevrey coefficients works at every order. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Family

variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}

def pref := F.M*Real.exp 1
def base := F.C*Real.exp 1

theorem coeff_bound (hy : y ∈ J) (v k : ℕ) : ‖F.coeff v k y‖ ≤ Gevrey.major F.pref F.base k := by
  have hk := (F.phase hy (k := k) le_rfl).coefficient v
  rw [one_pow,div_one] at hk
  have h := (div_le_iff₀ (by exact_mod_cast k.factorial_pos : 0 < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (k:ℝ)+1) k)
  rw [Real.exp_add,show Real.exp (k:ℝ) = Real.exp 1 ^ k by rw [← Real.exp_nat_mul,mul_one]] at h
  apply hk.trans
  rw [scale,mul_pow,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg F.nonneg (pow_nonneg F.pos.le k))).trans_eq
    (by unfold Gevrey.major pref base; rw [mul_pow]; ring)

def sum (j K : ℕ) (y : Y) (z w : ℂ) :=
  ∑ k ∈ Finset.range (j+1), Taylor.expand (fun z => F.layer k (y,z)) (K+1) z * w^k

lemma sum_eq (j K : ℕ) (y : Y) (z w : ℂ) :
    F.sum j K y z w = ∑ v ∈ Finset.range (K+1), z^v * ∑ k ∈ Finset.range (j+1), F.coeff v k y*w^k := by
  simp only [sum,Taylor.expand,coeff,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma half_sum (j : ℕ) : (∑ k ∈ Finset.range j, (1/2:ℝ)^k) ≤ 2 := by
  have hs : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    convert hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num) using 1
    norm_num
  exact (hs.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hs.tsum_eq

theorem approximate (hy : y ∈ J) (hz : ‖z‖ ≤ 1/2) {j} (hw : F.scale j*‖w‖ ≤ 1/2) (K : ℕ) :
    ‖F.read j ((y,z),w)-F.sum j K y z w‖ ≤
      2*F.M*(F.scale j*‖w‖)^(j+1) + 4*F.M*‖z‖^(K+1) := by
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hd := (F.disc hy hz' j).truncate (z := w) (by simpa [mul_comm] using hw) (j+1)
  rw [div_inv_eq_mul,mul_comm ‖w‖] at hd
  let g := fun w => F.read j ((y,z),w)
  have ht (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      ‖Taylor.term g k*w^k - Taylor.expand (fun z => F.layer k (y,z)) (K+1) z*w^k‖ ≤
        2*F.M*‖z‖^(K+1)*(1/2:ℝ)^k := by
    have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hv := (F.phase hy hk').truncate (z := z) (by simpa using hz) (K+1)
    rw [div_one] at hv
    unfold g
    rw [F.fixed hy hz' hk',← sub_mul,norm_mul,norm_pow]
    have hm := F.nonneg
    calc
      _ ≤ (2*(F.M*F.scale j^k)*‖z‖^(K+1))*‖w‖^k := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = (2*F.M*‖z‖^(K+1))*(F.scale j*‖w‖)^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (F.scale_pos j).le (norm_nonneg _)) hw _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Taylor.expand g (j+1) w) _).trans (add_le_add hd ?_)
  rw [Taylor.expand,sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [← Finset.mul_sum]
  have hm := F.nonneg
  exact (mul_le_mul_of_nonneg_left (half_sum _) (by positivity)).trans_eq (by ring)

end Family
end Hilbert16.Transfer.Slow

