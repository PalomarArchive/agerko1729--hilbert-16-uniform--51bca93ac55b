module

public import Hilbert16.Transfer.Sector.Radial
public import Hilbert16.Transfer.Sector.Expansion

@[expose] public section

/-! Euler integration of a homogeneous series, with the
coefficient multiplying the logarithm returned separately. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


def stop (s : ℝ) := if s < 0 then 0 else ⌊s⌋₊+1

lemma lt_stop (s : ℝ) (i : ℕ) : i < stop s ↔ (i:ℝ) ≤ s := by
  unfold stop
  split_ifs with h
  · simp [not_le_of_gt (h.trans_le (Nat.cast_nonneg (α := ℝ) i))]
  rw [Nat.lt_succ_iff,Nat.le_floor_iff (le_of_not_gt h)]

lemma after (s : ℝ) (i : ℕ) : stop s ≤ i ↔ s < (i:ℝ) := by
  simpa only [not_lt,not_le] using not_congr (lt_stop s i)

namespace Kernel
variable (F)

def take (s : ℝ) (i : ℕ) := if s=(i:ℝ) then F.coeff i else 0
def res (s : ℝ) := ∑ i ∈ Finset.range (stop s),F.take s i
def raw (s : ℝ) : Kernel := ⟨0,fun i => F.coeff i/(s-i:ℝ)⟩
def int (s : ℝ) : Kernel := {(F.raw s) with
  funOf := (F.raw s).poly s (stop s) + primitive (F.error s (stop s))}

lemma take_of_lt {j : ℕ} (h : s < j) : F.take s j=0 := by rw [take,ite_eq_right h.ne]
lemma res_eq (i : ℕ) : F.res i = F.coeff i := by
  unfold res
  rw [Finset.sum_eq_single i]
  · simp [take]
  · intro j _ hj; simp [take,Ne.symm hj]
  exact fun hi => (hi (Finset.mem_range.mpr ((lt_stop _ _).mpr le_rfl))).elim

lemma res_cases (s : ℝ) : F.res s = 0 ∨ ∃ i : ℕ, s=i ∧ F.res s = F.coeff i := by
  by_cases h : ∃ i : ℕ, s=i
  · obtain ⟨i,rfl⟩ := h
    exact .inr ⟨i,rfl,F.res_eq _⟩
  push Not at h
  exact .inl (Finset.sum_eq_zero fun i _ => by simp [take,h i])

lemma euler_term (s : ℝ) (hz : z ∈ P.region) (i : ℕ) :
    HasDerivAt ((F.raw s).term s i) ((F.term s i z-F.take s i)/z) z := by
  refine ((power_deriv (s-i) hz).const_mul (F.coeff i/(s-i:ℝ))).congr_deriv ?_
  rw [power_sub,power_one (P.nz hz),term,take]
  split_ifs with h
  · simp [h]
  rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)),sub_zero,mul_div_assoc]

lemma euler_poly (s : ℝ) (hz : z ∈ P.region) :
    HasDerivAt ((F.raw s).poly s (stop s)) ((F.poly s (stop s) z-F.res s)/z) z := by
  unfold poly res
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  exact HasDerivAt.fun_sum fun i _ => F.euler_term s hz i

lemma light_term (D : Profile) {i : ℕ} (hi : D.exp < i) :
    Light P D k (F.term D.exp i) i ‖F.coeff i‖ := by
  refine ⟨hi,norm_nonneg _,fun _ hz => analyticAt_const.mul (power_hol _ hz),?_⟩
  intro w hw
  rw [term,norm_mul]
  exact mul_le_mul_of_nonneg_left (D.term_le k hw i) (norm_nonneg _)

lemma primitive_term (D : Profile) {i : ℕ} (hi : D.exp < i) (hz : z ∈ P.region) :
    primitive (F.term D.exp i) z = (F.raw D.exp).term D.exp i z := by
  refine (F.light_term D (k:=1) hi).exact ((F.raw D.exp).light_term D hi) ?_ hz
  intro w hw
  simpa only [F.take_of_lt hi,sub_zero] using F.euler_term D.exp hw i

end Kernel

namespace Valid
variable (h : Valid P D k C F M) {j : ℕ}
include h

lemma light_far (hj : D.exp < j) :
    Light (D.far P k) D k (F.error D.exp j) j (M*D.budget C j) :=
  ⟨hj,mul_nonneg h.nonneg (D.budget_nonneg h.pos _),fun _ hz => (h.hol _ (D.near hz)).sub (F.poly_hol _ _ _ hz),
    fun z hz => (h.error _ _ hz).trans_eq (by rw [D.cost_ray,← mul_assoc]; rfl)⟩

lemma light (hj : D.exp < j) : ∃ N,Light P D k (F.error D.exp j) j N := by
  let r := k*(D.high+1)
  let A := M + ∑ i ∈ Finset.range j, ‖F.coeff i‖*(2:ℝ)^i
  have hk := h.shift
  have hp := D.hpos
  have hr : 0 < r := by unfold r; positivity
  have hM := h.nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  let B := max (A*r^j) (M*D.budget C j)
  refine ⟨B,hj,(mul_nonneg ha (pow_nonneg hr.le _)).trans (le_max_left _ _),
    fun _ hz => (h.hol _ hz).sub (F.poly_hol _ _ _ hz),?_⟩
  intro z hz
  have hh := zero_lt_one.trans_le (P.big hz)
  have ht := D.ray_pos k j hh
  by_cases hs : r < P.R z
  · exact ((h.light_far hj).bound _ ((P.raised _).mpr ⟨hz,hs⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have hd : ‖F.error D.exp j z‖ ≤ A*D.weight k (P.R z) := by
    rw [show A*D.weight k (P.R z)=M*D.weight k (P.R z)+_ from add_mul _ _ _]
    exact (norm_sub_le _ _).trans (add_le_add (h.bound _ hz) (F.poly_bound _ _ hz _))
  refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le))
  rw [Profile.ray,mul_mul_mul_comm,← mul_pow]
  apply le_mul_of_one_le_right (mul_nonneg ha (D.weight_pos _ _).le)
  apply one_le_pow₀
  rw [← mul_div_assoc,le_div_iff₀ hh,one_mul]
  linarith

theorem int_deriv (hz : z ∈ P.region) :
    HasDerivAt (F.int D.exp).funOf ((F.funOf z-F.res D.exp)/z) z := by
  obtain ⟨B,hB⟩ := h.light ((after _ _).mp le_rfl)
  refine ((F.euler_poly D.exp hz).add (hB.derivative hz)).congr_deriv ?_
  unfold Kernel.error; rw [Pi.sub_apply]; ring

theorem int_tail (hz : z ∈ P.region) (hj : stop D.exp ≤ j) :
    (F.int D.exp).error D.exp j z = primitive (F.error D.exp j) z := by
  induction j,hj using Nat.le_induction with
  | base =>
    change _ + primitive _ z - (F.raw D.exp).poly _ _ _ = _
    exact add_sub_cancel_left _ _
  | succ j hj ih =>
    have hv := (after _ _).mp hj
    obtain ⟨B,hB⟩ := h.light hv
    rw [Kernel.error_succ,ih,show F.error D.exp (j+1)=F.error D.exp j-F.term D.exp j
      from funext (F.error_succ _ _),hB.subtract (F.light_term D hv) hz,F.primitive_term D hv hz]
    rfl

end Valid
end Hilbert16.Transfer.Sector

