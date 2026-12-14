module

public import Hilbert16.Transfer.Sector.Radius

@[expose] public section

/-! Remainder estimates for an Euler primitive at large
radius. The lattice gap controls division on either side
of a logarithmic resonance. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

variable {δ : ℝ}

structure Spacing (δ s : ℝ) : Prop where
  pos : 0 < δ
  gap : ∀ i : ℕ, s ≠ i → δ ≤ |s-i|

def margin (δ : ℝ) := max (2/δ) (1-Real.exp (-δ))⁻¹
lemma margin_pos (h : 0 < δ) : 0 < margin δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)

namespace Valid
variable (h : Valid P D k C F M) (hs : Spacing δ D.exp)
include h hs

lemma coeff_int (i : ℕ) : ‖(F.int D.exp).coeff i‖ ≤ (M/δ)*D.budget C i := by
  change ‖F.coeff i / ↑(D.exp-i)‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
  have hd := D.budget_nonneg h.pos i
  have hp := h.nonneg
  have ht := hs.pos
  by_cases he : D.exp=i
  · simp only [he,sub_self,abs_zero,div_zero]; positivity
  exact div_le_div₀ (mul_nonneg hp hd) (h.coeff i) ht (hs.gap i he)

lemma int_term (hz : z ∈ P.region) (i : ℕ) :
    ‖(F.int D.exp).term D.exp i z‖ ≤ M*margin δ/2 * D.cost k C i (P.R z) := by
  have hd := D.budget_nonneg h.pos i
  have hp := h.nonneg
  have ht := hs.pos
  have hu : M/δ ≤ M*margin δ/2 := by
    have hk : 2/δ ≤ margin δ := le_max_left _ _
    simp only [div_eq_mul_inv] at hk ⊢
    linarith only [mul_le_mul_of_nonneg_left hk hp]
  rw [Kernel.term,norm_mul]
  calc
    _ ≤ (M/δ*D.budget C i) * (D.weight k (P.R z) * (2/P.R z)^i) :=
      mul_le_mul (h.coeff_int hs i) (D.term_le k hz i) (norm_nonneg _) (by positivity)
    _ = M/δ * D.cost k C i (P.R z) := by unfold Profile.cost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (D.cost_nonneg h.pos (zero_le_one.trans (P.big hz)) _ _)

lemma int_far (hz : z ∈ (D.far P k).region) {j : ℕ} (hj : stop D.exp ≤ j) :
    ‖(F.int D.exp).error D.exp j z‖ ≤ M*margin δ * D.cost k C j (P.R z) := by
  have hv := (after _ _).mp hj
  have hu := hs.gap j hv.ne
  rw [abs_of_neg (sub_neg.mpr hv)] at hu
  have hg : (1-Real.exp (-(j-D.exp)))⁻¹ ≤ margin δ := by
    refine le_trans ?_ (le_max_right _ _)
    exact inv_anti₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs.pos)))
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _)
  rw [h.int_tail (D.near hz) hj]
  refine ((h.light_far hv).size hz).trans ?_
  change (M*D.budget C j*D.ray k j (P.R z)) * _ ≤ _
  rw [mul_assoc M,← D.cost_ray,mul_right_comm M (margin δ)]
  exact mul_le_mul_of_nonneg_left hg (mul_nonneg h.nonneg (D.cost_nonneg h.pos (zero_le_one.trans (P.big (D.near hz))) _ _))

variable (hk : 48*C ≤ k) (hf : D.fast=0)
include hk hf

lemma int_error (hz : z ∈ (D.far P k).region) (j : ℕ) :
    ‖(F.int D.exp).error D.exp j z‖ ≤ M*margin δ * D.cost k C j (P.R z) := by
  suffices hh : ∀ N i : ℕ, stop D.exp ≤ i+N →
      ‖(F.int D.exp).error D.exp i z‖ ≤ M*margin δ * D.cost k C i (P.R z) from
    hh (stop D.exp) j (by omega)
  intro N
  induction N with
  | zero => exact fun _ hi => h.int_far hs hz hi
  | succ N ih =>
    intro i hi
    by_cases he : stop D.exp ≤ i
    · exact h.int_far hs hz he
    have hr := ((P.raised _).mp hz).2
    have ht := D.geometric (zero_lt_one.trans_le h.size) hk hf (lt_of_not_ge he) hr.le
    have hu := (ih (i+1) (by omega)).trans (mul_le_mul_of_nonneg_left ht (mul_nonneg h.nonneg (margin_pos hs.pos).le))
    rw [show (F.int D.exp).error D.exp i z = (F.int D.exp).error D.exp (i+1) z + (F.int D.exp).term D.exp i z
      by rw [Kernel.error_succ,sub_add_cancel]]
    exact (norm_add_le _ _).trans ((add_le_add hu (h.int_term hs (D.near hz) i)).trans_eq (by ring))

lemma int_large (hz : z ∈ (D.far P k).region) :
    ‖(F.int D.exp).funOf z‖ ≤ M*margin δ * D.weight k (P.R z) := by
  simpa only [Kernel.error_zero,Profile.cost_zero] using h.int_error hs hk hf hz 0

omit hs in
lemma res_large (hz : z ∈ (D.far P k).region) : ‖F.res D.exp‖ ≤ M*D.weight k (P.R z) := by
  rcases F.res_cases D.exp with he|⟨j,hj,he⟩
  · rw [he,norm_zero]; exact mul_nonneg h.nonneg (D.weight_pos _ _).le
  have hw := D.near hz
  have hh : ∀ i : ℕ, i ≤ stop D.exp → D.cost k C i (P.R z) ≤ D.weight k (P.R z) := by
    intro i hi
    induction i with
    | zero => rw [D.cost_zero]
    | succ i ih =>
      have hv := D.geometric (zero_lt_one.trans_le h.size) hk hf (Nat.lt_of_succ_le hi) ((P.raised _).mp hz).2.le
      exact hv.trans ((half_le_self (D.cost_nonneg h.pos (zero_le_one.trans (P.big hw)) k i)).trans (ih (by omega)))
  have ht := h.term hw j
  rw [Kernel.term,hj,sub_self,power_zero,mul_one,← he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hh j ((lt_stop _ _).mpr hj.ge).le) h.nonneg)

end Valid
end Hilbert16.Transfer.Sector

