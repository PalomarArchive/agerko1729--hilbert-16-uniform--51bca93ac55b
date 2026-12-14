module

public import Hilbert16.Transfer.Sector.Convolution
public import Hilbert16.Transfer.Sector.Primitive

@[expose] public section

/-! Widening the jet radius gives a comparison valid
on the entire sector. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


namespace Profile
variable (D)

lemma cost_eq (k C : ℝ) (j : ℕ) (r : ℝ) :
    D.cost k C j r = D.weight k r*(2*C*(D.size+j)/r)^j := by
  unfold cost budget
  rw [mul_assoc,← mul_pow]
  congr 2; ring

lemma cost_le (hC : 0 ≤ C) (h : C ≤ s) (hr : 0 < r) (j : ℕ) :
    D.cost k C j r ≤ D.cost k s j r := by
  have := D.size_pos
  have := D.weight_pos k r
  rw [cost_eq,cost_eq]
  gcongr

lemma small_cost (hk : 1 ≤ k) (hC : 1 ≤ C) (hr : 0 < r) (hs : r ≤ k*(D.high+1))
    {i j : ℕ} (hi : i ≤ j) :
    D.cost k C i r ≤ D.cost k (2*k*C) j r * (1/2:ℝ)^i := by
  by_cases he : j=0
  · have : i=0 := by omega
    simp [this,he]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero he
  let v := 2*(2*k*C)*(D.size+j)/r
  have hsize := D.size_pos
  have hv : 1 ≤ v := by
    unfold v; rw [le_div_iff₀ hr,one_mul]
    refine hs.trans ?_
    have ht : D.high ≤ D.size := by unfold size; linarith [D.lpos,D.fpos]
    have := D.hpos
    gcongr
    nlinarith
  have hu : 2*C*(D.size+i)/r ≤ v*(1/2:ℝ) := by
    rw [show v*(1/2:ℝ)=2*(k*C)*(D.size+j)/r by unfold v; ring]
    gcongr
    exact le_mul_of_one_le_left (by linarith) hk
  have hh := (pow_le_pow_left₀ (by positivity) hu i)
  rw [mul_pow] at hh
  have hd := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv hi) (by positivity))
  rw [cost_eq,cost_eq,mul_assoc (D.weight _ _)]
  exact mul_le_mul_of_nonneg_left hd (D.weight_pos _ _).le

lemma budget_factorial (hC : 0 ≤ C) (i : ℕ) :
    D.budget C i ≤ Real.exp D.size * (3*C)^i * i.factorial := by
  have hd := D.size_pos
  have hh := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (D.size+i) (by positivity) i)
  rw [Real.exp_add,show Real.exp (i:ℝ)=(Real.exp 1)^i by rw [← Real.exp_nat_mul,mul_one]] at hh
  unfold budget
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [show C^i*(Real.exp D.size*(Real.exp 1)^i*i.factorial)=Real.exp D.size*((Real.exp 1)^i*C^i)*i.factorial by ring]
  gcongr
  exact Real.exp_one_lt_three.le

end Profile

namespace Valid
variable (h : Valid P D k C F M)
include h

theorem global (hz : z ∈ P.region) (j : ℕ) :
    ‖F.error D.exp j z‖ ≤ 3*M*D.cost k (2*k*C) j (P.R z) := by
  have hh := zero_lt_one.trans_le (P.big hz)
  have hK := h.shift
  have hC := h.size
  have hM := h.nonneg
  by_cases ht : k*(D.high+1) < P.R z
  · exact (h.error _ _ ((P.raised _).mpr ⟨hz,ht⟩)).trans
      (mul_le_mul (by linarith) (D.cost_le h.pos (by nlinarith) hh j) (D.cost_nonneg h.pos hh.le _ _) (by positivity))
  let B := M*D.cost k (2*k*C) j (P.R z)
  have hB : 0 ≤ B := mul_nonneg hM (D.cost_nonneg (by positivity) hh.le _ _)
  have hg (i : ℕ) (hi : i ≤ j) : M*D.cost k C i (P.R z) ≤ B*(1/2:ℝ)^i := by
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.small_cost hK hC hh (le_of_not_gt ht) hi) hM
  have hp : ‖F.poly D.exp j z‖ ≤ B*2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
      (h.term hz _).trans (hg i (Finset.mem_range.mp hi).le)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_half j) hB
  have hv := hg 0 (Nat.zero_le _)
  rw [Profile.cost_zero,pow_zero,mul_one] at hv
  exact (norm_sub_le _ _).trans ((add_le_add ((h.bound _ hz).trans hv) hp).trans_eq (by unfold B; ring))

end Valid
end Hilbert16.Transfer.Sector

