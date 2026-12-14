module

public import Hilbert16.Transfer.Sector.Convolution

@[expose] public section

/-! Stability under products, uniformly in the homogeneous
degrees of both factors. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

namespace Valid
variable {N : ℝ} {A B : Profile} (hf : Valid P A k C F M) (hg : Valid P B k C G N) (hm : Profile.Merge A B D)
include hf hg hm

lemma product_coeff (j : ℕ) : ‖(F.times G).coeff j‖ ≤ 4*(M*N*D.budget C j) := by
  have hm' := mul_nonneg hf.nonneg hg.nonneg
  refine split_sum le_rfl (mul_nonneg hm' (D.budget_nonneg hf.pos j)) fun i hi => ?_
  rw [norm_mul]
  refine (mul_le_mul (hf.coeff i) (hg.coeff (j-i)) (norm_nonneg _) (mul_nonneg hf.nonneg (A.budget_nonneg hf.pos _))).trans ?_
  have he := mul_le_mul_of_nonneg_left (hm.triangle hf.pos i (j-i)) hm'
  rw [show i+(j-i)=j by omega] at he
  convert he using 1 <;> ring

lemma product_error (hz : z ∈ (D.far P k).region) (j : ℕ) :
    ‖(F.times G).error D.exp j z‖ ≤ 6*(M*N*D.cost k C j (P.R z)) := by
  have hm' := mul_nonneg hf.nonneg hg.nonneg
  have hk := zero_le_one.trans hf.shift
  have ht := D.near hz
  have hr := zero_lt_one.trans_le (P.big ht)
  have hh := hm.far hk hz
  have hi := hm.flip.far hk hz
  let L := M*N*D.cost k C j (P.R z)
  have hL : 0 ≤ L := mul_nonneg hm' (D.cost_nonneg hf.pos hr.le k j)
  have hb (i : ℕ) (hi : i ≤ j) (u v : ℂ) (hu : ‖u‖ ≤ M*A.cost k C i (P.R z))
      (hv : ‖v‖ ≤ N*B.cost k C (j-i) (P.R z)) :
      ‖u*v‖ ≤ L*((1/2:ℝ)^i+(1/2:ℝ)^(j-i)) := by
    rw [norm_mul]
    refine (mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hf.nonneg (A.cost_nonneg hf.pos hr.le k i))).trans ?_
    have he := mul_le_mul_of_nonneg_left (hm.costs hk hf.pos hr i (j-i)) hm'
    rw [show i+(j-i)=j by omega] at he
    unfold L; convert he using 1 <;> ring
  have hu : ‖F.error A.exp j z * G.funOf z‖ ≤ 2*L := by
    refine (hb j le_rfl _ _ (hf.error j z hh) (by rw [Nat.sub_self,Profile.cost_zero]; exact hg.bound _ ht)).trans ?_
    rw [Nat.sub_self,pow_zero,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [pow_le_one₀ (n:=j) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]) hL
  have hv : ‖∑ i ∈ Finset.range j, F.term A.exp i z * G.error B.exp (j-i) z‖ ≤ 4*L :=
    split_sum (Nat.le_succ j) hL fun i h => hb _ h.le _ _ (hf.term ht i) (hg.error _ _ hi)
  rw [← hm.exp_eq,Kernel.error_times]
  exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (by unfold L; ring))

theorem times : Valid P D k C (F.times G) (6*M*N) := by
  have hv := hf.nonneg
  have hh := hg.nonneg
  refine ⟨by positivity,hf.size,hf.shift,fun _ hz => (hf.hol _ hz).mul (hg.hol _ hz),?_,?_,?_⟩
  · intro z hz
    have ht := (A.weight_pos k (P.R z)).le
    have hr := zero_lt_one.trans_le (P.big hz)
    simp only [Kernel.times,Pi.mul_apply,norm_mul]
    refine (mul_le_mul (hf.bound _ hz) (hg.bound _ hz) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    have := (B.weight_pos k (P.R z)).le
    exact mul_le_mul (by gcongr; linarith) (hm.weight_le (zero_le_one.trans hf.shift) hr) (by positivity) (by positivity)
  · intro j
    refine (hf.product_coeff hg hm j).trans ?_
    have := D.budget_nonneg hf.pos j
    rw [← mul_assoc,← mul_assoc]
    gcongr
    norm_num
  exact fun j z hz => (hf.product_error hg hm hz j).trans_eq (by ring)

end Valid
end Hilbert16.Transfer.Sector

