module

public import Hilbert16.Transfer.Clusters.Project

@[expose] public section

/-! Exponentially small remainder after extracting the entire
clusters at a finite set of small limiting charges. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Rates
variable {A : ℝ} (R : Rates A)
namespace Guard
variable {R} {H C : ℝ} (G : R.Guard H)

variable (h : R.Zone c z)

lemma above (_hl : R.Legal l) (hv : ∀ a ∈ l, H < a.1) :
    residue (R.cut H) c z l = kernel l (c,z) := by
  rw [residue,Finset.sum_eq_zero,sub_zero]
  intro k hk
  have he : ¬ k.Subperm l := by
    intro he
    obtain ⟨hu,_,hh⟩ := (R.mem_cut _ _).mp hk
    obtain ⟨b,hb,hv'⟩ := hu.key
    exact (hv b (he.subset hb)).not_ge (hv'.le.trans hh)
  rw [projector_zero k _ he,zero_mul]

include h

lemma above_bound (hl : R.Legal l) (hv : ∀ a ∈ l, H < a.1) :
    ‖residue (R.cut H) c z l‖ ≤ Real.exp (-H*z.re/4)*G.norming (order l) := by
  rw [above hl hv]
  cases l with
  | nil => exact (hl.nonempty rfl).elim
  | cons a l =>
    have ht (u) (hu : u ∈ a::l) : H*z.re/2 ≤ total u c z :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv _ hu).le h.1.le) (by norm_num)).trans
        (h.lower (hl.mem u hu))
    have he := (h.cone hl).factorial ht
    rw [show -(H*z.re/2)/2=-H*z.re/4 by ring,mul_div_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_left (G.base _) (Real.exp_pos _).le)

theorem error (hc : ‖c‖ < G.radius) (hl : R.Legal l) :
    ‖residue (R.cut H) c z l‖ ≤ Real.exp (-H*z.re/4)*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases he : ∀ a ∈ l, H < a.1
    · exact G.above_bound h hl he
    push Not at he
    obtain ⟨a,ha,ha'⟩ := he
    by_cases hf : Flat l
    · have hv : l ∈ R.cut H := (R.mem_cut _ _).mpr ⟨hl,hf,(same hf ha).symm.le.trans ha'⟩
      rw [residue_flat hv hf,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (G.norming_pos _).le
    let p := pivot hf
    have hm := (p.min a ha).trans ha'
    rw [residue_split hf (G.nonzero hc hl p hm)]
    exact G.bound_cut hc hl p hm (ih _ (p.short _) (hl.left p)) (ih _ (p.short _) (hl.right p))

end Guard
end Rates
end Hilbert16.Transfer.Cluster

