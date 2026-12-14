module

public import Hilbert16.Transfer.Sector.Scalar

@[expose] public section

/-! The residue can itself be used as a homogeneous coefficient
with a single nonzero term. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

variable {δ : ℝ}
namespace Valid
variable (h : Valid P D k C F M) (hs : Spacing δ D.exp) (hk : 48*C ≤ k) (hf : D.fast=0)
include h hs hk hf

lemma residue : Valid P D k C (F.residue D.exp) (M*Real.exp 2) := by
  have hp := h.nonneg
  have hh : M ≤ M*Real.exp 2 := le_mul_of_one_le_right hp (Real.one_le_exp (by norm_num))
  refine ⟨by positivity,h.size,h.shift,fun _ _ => analyticAt_const,fun _ hz => (h.int_bound hs hk hf hz).2,?_,?_⟩
  · intro i
    have := D.budget_nonneg h.pos i
    change ‖F.take _ i‖ ≤ _
    unfold Kernel.take
    split_ifs
    · exact (h.coeff _).trans (mul_le_mul_of_nonneg_right hh this)
    rw [norm_zero]; positivity
  intro i z hz
  have ht := D.near hz
  have hcost := D.cost_nonneg h.pos (zero_le_one.trans (P.big ht)) k
  have hpos := hcost i
  by_cases hi : stop D.exp ≤ i
  · rw [Kernel.res_after _ _ hi,norm_zero]; positivity
  rw [Kernel.res_before _ _ (lt_of_not_ge hi)]
  rcases F.res_cases D.exp with he|⟨j,hj,he⟩
  · rw [he,norm_zero]; positivity
  have hb := h.term ht j
  rw [Kernel.term,hj,sub_self,power_zero,mul_one,← he] at hb
  have hle : i ≤ j := Nat.cast_le.mp (((lt_stop _ _).mp (lt_of_not_ge hi)).trans_eq hj)
  refine hb.trans (mul_le_mul hh ?_ (hcost j) (by positivity))
  have hg (n : ℕ) (hn : i ≤ n) (hv : n ≤ j) : D.cost k C n (P.R z) ≤ D.cost k C i (P.R z) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hu : n < stop D.exp := (lt_stop _ _).mpr (hj.symm ▸ Nat.cast_le.mpr (show n ≤ j by omega))
      exact ((D.geometric (zero_lt_one.trans_le h.size) hk hf hu ((P.raised _).mp hz).2.le).trans
        (half_le_self (hcost n))).trans (ih (by omega))
  exact hg j hle le_rfl

end Valid
end Hilbert16.Transfer.Sector

