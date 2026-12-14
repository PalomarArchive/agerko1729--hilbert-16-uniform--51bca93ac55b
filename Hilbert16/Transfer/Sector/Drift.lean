module

public import Hilbert16.Transfer.Sector.Kernel

@[expose] public section

/-! Formal inversion of differentiation plus a nonzero constant
on a homogeneous series. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


namespace Kernel
variable (F : Kernel)

def response (s a : ℝ) : ℕ → ℂ
  | 0 => F.coeff 0/a
  | i+1 => (F.coeff (i+1) - (s-i:ℝ)*response s a i)/a

def invert (P : Plane) (s a : ℝ) : Kernel :=
  ⟨P.solve a F.funOf,F.response s a⟩

def drift (s a : ℝ) (i : ℕ) := (s-i:ℝ)*F.response s a i

lemma poly_deriv (ha : a ≠ 0) (hz : z ∈ P.region) (j : ℕ) :
    HasDerivAt ((F.invert P s a).poly s (j+1))
      (F.poly s (j+1) z + F.drift s a j*power (s-(j+1)) z - a*(F.invert P s a).poly s (j+1) z) z := by
  have hd (j : ℕ) : HasDerivAt ((F.invert P s a).term s j) (F.drift s a j*power (s-(j+1)) z) z := by
    refine ((power_deriv (s-j) hz).const_mul (F.response s a j)).congr_deriv ?_
    rw [sub_sub,drift]; ring
  have hn := Complex.ofReal_ne_zero.mpr ha
  have hs (j : ℕ) : (F.invert P s a).poly s (j+1) = (F.invert P s a).poly s j + (F.invert P s a).term s j :=
    funext fun z => poly_succ _ _ _ z
  induction j with
  | zero =>
    rw [show (F.invert P s a).poly s (0+1)=(F.invert P s a).term s 0 by funext w; simp [poly]]
    refine (hd 0).congr_deriv ?_
    simp only [poly_succ,poly_zero,zero_add,term,invert,response]
    field_simp; ring
  | succ j ih =>
    rw [hs]
    refine (ih.add (hd _)).congr_deriv ?_
    have he : a*(F.invert P s a).term s (j+1) z = F.term s (j+1) z-F.drift s a j*power (s-(j+1)) z := by
      simp only [term,invert,response,drift,Nat.cast_succ,← mul_assoc,mul_div_cancel₀ _ hn,sub_mul]
    rw [poly_succ F s (j+1),Pi.add_apply,mul_add,he]
    ring

end Kernel

lemma Profile.budget_step (D : Profile) (hC : 0 ≤ C) (i : ℕ) :
    C*|D.exp-i| *D.budget C i ≤ D.budget C (i+1) := by
  have ht : |D.exp-i| ≤ D.size+(↑(i+1):ℝ) := by
    refine (abs_sub _ _).trans (add_le_add D.abs_exp ?_)
    simp
  have hp := D.size_pos
  rw [Profile.budget,Profile.budget,pow_succ']
  gcongr
  exact Nat.le_succ _

namespace Valid
variable (h : Valid P D k C F M) (ha : 2 ≤ C*|a|)
include h ha

lemma step_bound (i : ℕ) (hi : ‖F.response D.exp a i‖ ≤ 2*M/|a| *D.budget C i) :
    ‖F.drift D.exp a i‖ ≤ M*D.budget C (i+1) := by
  have hn : 0 < |a| := by by_contra! he; linarith [mul_nonpos_of_nonneg_of_nonpos h.pos he]
  have hb : 2/|a| ≤ C := (div_le_iff₀ hn).mpr ha
  rw [Kernel.drift,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |D.exp-i| *(2*M/|a| *D.budget C i) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    _ = M*(2/|a| *|D.exp-i| *D.budget C i) := by ring
    _ ≤ M*(C*|D.exp-i| *D.budget C i) := by have := h.nonneg; have := D.budget_nonneg h.pos i; gcongr
    _ ≤ M*D.budget C (i+1) := mul_le_mul_of_nonneg_left (D.budget_step h.pos i) h.nonneg

lemma response (i : ℕ) : ‖F.response D.exp a i‖ ≤ 2*M/|a| *D.budget C i := by
  induction i with
  | zero =>
    rw [Kernel.response,norm_div,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((h.coeff _).trans (by simp; linarith [h.nonneg])) (abs_nonneg _)
  | succ i ih =>
    rw [Kernel.response,norm_div,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    exact (add_le_add (h.coeff _) (h.step_bound ha i ih)).trans_eq (by ring)

lemma drift (i : ℕ) : ‖F.drift D.exp a i‖ ≤ M*D.budget C (i+1) :=
  h.step_bound ha i (h.response ha i)

end Valid
end Hilbert16.Transfer.Sector

