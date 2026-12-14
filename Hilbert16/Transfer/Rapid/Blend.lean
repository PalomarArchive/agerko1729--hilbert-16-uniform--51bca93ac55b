module

public import Hilbert16.Transfer.Rapid.Rectangle

@[expose] public section

/-! A polynomially weighted power series in two arguments,
for the damped degrees and the inverse slow clock. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}

def blend (j : ℕ) (g : ℕ → ℂ) (z : ℂ × ℂ) := ∑ m ∈ degrees j,g m*z.1^j*z.2^(2*j-m)

lemma degrees_le (j : ℕ) : (degrees j).card ≤ 3^j := by
  simp only [degrees,Finset.card_range]
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ]; omega

variable {g : ℕ → ℂ} {x : ℂ × ℂ} {C H h : ℝ}

lemma blend_bound (hx : ‖x.2‖ ≤ 1) (hg : ∀ m, ‖g m‖ ≤ C) (j : ℕ) :
    ‖blend j g x‖ ≤ C*(3*‖x.1‖)^j := by
  have hc := (norm_nonneg _).trans (hg 0)
  calc
    _ ≤ ∑ m ∈ degrees j,‖g m*x.1^j*x.2^(2*j-m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ degrees j,C*‖x.1‖^j := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_mul,norm_mul,norm_pow,norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
        (mul_le_mul_of_nonneg_right (hg _) (by positivity))
    _ ≤ (3:ℝ)^j*(C*‖x.1‖^j) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degrees_le j) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma geometric : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) using 1
  norm_num

structure SumBound (C h : ℝ) (g : ℕ → ℂ) : Prop where
  pos : 0 ≤ h
  short : h ≤ 1/2
  bound : ∀ j, ‖g j‖ ≤ C*h^j

lemma blends {f : ℕ → ℕ → ℂ} (hx : ‖x.2‖ ≤ 1) (hh : 0 ≤ H) (hs : 3*H*‖x.1‖ ≤ 1/2)
    (hf : ∀ j m, ‖f j m‖ ≤ C*H^j) : SumBound C (3*H*‖x.1‖) (fun j => blend j (f j) x) :=
  ⟨by positivity,hs,fun j => (blend_bound hx (hf j) j).trans_eq (by simp only [mul_pow]; ring)⟩

namespace SumBound
variable (hg : SumBound C h g)
include hg

lemma pref : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg.bound 0)
lemma half (j) : ‖g j‖ ≤ C*(1/2:ℝ)^j :=
  (hg.bound j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.pos hg.short _) hg.pref)
lemma sums : HasSum g (∑' j,g j) := ((geometric.summable.mul_left C).of_norm_bounded hg.half).hasSum
lemma price : ‖∑' j,g j‖ ≤ C*2 := hg.sums.norm_le_of_bounded (geometric.mul_left _) hg.half
lemma tail (N : ℕ) : ‖(∑' j,g j) - ∑ j ∈ Finset.range N,g j‖ ≤ 2*C*h^N := by
  have hv := hg.sums.summable
  rw [← hv.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have ht (j) : ‖g (j+N)‖ ≤ (C*h^N)*(1/2:ℝ)^j := by
    refine (hg.bound _).trans ?_
    rw [add_comm,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.pos hg.short j) (mul_nonneg hg.pref (pow_nonneg hg.pos _))
  exact (((summable_nat_add_iff N).mpr hv).hasSum.norm_le_of_bounded (geometric.mul_left _) ht).trans_eq (by ring)

end SumBound
end Rapid
end Hilbert16.Transfer.Cluster
