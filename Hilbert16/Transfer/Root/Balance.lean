module

public import Hilbert16.Transfer.Root.Majorant
public import Hilbert16.Transfer.Sector.Defect

@[expose] public section

/-! Cancellation in the linearization equation leaves
only terms beyond the frozen charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)
open scoped Classical


def error (κ : ℝ) (w z : ℂ) := A.J κ w z + A.V κ w z*A.RHS w z + A.T κ w z - A.R κ w*A.U κ w z

namespace Point
variable {A B} (h : A.Point B κ C w z)
include h

theorem defect : ‖A.error κ w z‖ ≤ 4*(3200*tax)^2*Real.exp (1-κ) := by
  let D := 3200*tax
  have ht : 1 ≤ D := by unfold D; linarith [tax_one]
  have hr := A.rates B
  have hc := A.caps B
  have hi : 0 ≤ ∑' p,A.cap p B := tsum_nonneg fun p => A.cap_pos p B
  have hm : ∑' p,A.cap p B ≤ D := A.cap_size B
  have hp : ε*(∑' i,B.V i) ≤ D := (mul_le_of_le_one_left (tsum_nonneg B.positive) B.small).trans (B.bound.trans (by linarith))
  obtain ⟨a,ha,h₁⟩ := Mask.pair (fun i => (h.active i).full_intact (h.force i)) (fun p => (h.sharp p).cut_intact)
    h.sumRHS h.sumV (B.sums.hasSum.mul_left _) hc.hasSum
  obtain ⟨b,hb,h₂⟩ := Mask.pair (fun i : I × Twig I => (h.rate i.2 i.1).cut_intact) (fun p => (h.reduced p).cut_intact)
    h.sumR h.sumReduced hr.1.hasSum hc.hasSum
  let f := fun p => cut κ (A.N p) (A.kick p w z)
  have hδ : HasSum (fun p => f (.alter p)) (-A.T κ w z) := by
    refine h.sumT.neg.congr_fun fun p => ?_
    simp only [f,N_change,kick_alter,cut,mul_neg]
  have hf : HasSum (fun v : I × Twig I => f (.force v.1 v.2)) (-(A.RHS w z*A.V κ w z+a)+A.R κ w*z) := by
    refine (h₁.neg.add (h.sumR.mul_right z)).congr_fun fun v => ?_
    simp only [f,kick_force,cut,N_force,mul_add,mul_neg,mul_assoc]
  have hg : HasSum (fun v : (I × Twig I) × Twig I => f (.branch v.1.1 v.1.2 v.2)) (A.R κ w*(A.U κ w z-z)+b) :=
    h₂.congr_fun fun v => by simp only [f,kick_branch,N_branch,Site.reduced]
  have he := h.sumJ.unique (Twig.series (V:=f) hδ hf hg)
  rw [show f .seed=0 by simp [f,kick,drift,cut]] at he
  rw [show A.error κ w z=b-a by unfold Site.error; rw [he]; ring]
  refine (norm_sub_le _ _).trans ((add_le_add hb ha).trans ?_)
  have hu := Real.exp_pos (1-κ)
  have hd := mul_nonneg hi hu.le
  have he' : (∑' p,A.capRate B p) ≤ D := hr.2
  change _ ≤ 4*D^2*_
  linarith only [mul_le_mul_of_nonneg_right he' hd,mul_le_mul_of_nonneg_right hp hd,
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ D*Real.exp (1-κ))]

end Point
end Site
end Hilbert16.Transfer.Sector.Root

