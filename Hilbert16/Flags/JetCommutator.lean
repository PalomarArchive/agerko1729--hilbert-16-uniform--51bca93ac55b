module

public import Hilbert16.Flags.JetRoot

@[expose] public section

/-! The commutator defect of the implicit germ
retains the common factor in the defects of its equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit
variable {α X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {s : α → X → E} {K : α → X × E → E} {N : ℕ}

def commOp (I : X →L[ℝ] X) (J : E →L[ℝ] E) : (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ X X E).flip I - (ContinuousLinearMap.compL ℝ X E E) J

namespace JetRoot
variable (h : JetRoot l V N K s x) (I : X →L[ℝ] X) (J : E →L[ℝ] E)
local notation "P" => (fun a => (x a,s a (x a)))
include h

theorem commutator
    (hP : JetLoss l V W N (fun a => comm I J ∘ dp (K a)) P)
    (hS : JetLoss l V W N (fun a => comm J J ∘ ds (K a)) P) :
    JetLoss l V W N (fun a => comm I J ∘ fderiv ℝ (s a)) x := by
  have hs := h.bound.lower (Nat.le_succ N)
  have hd := h.bound.diff h.late
  have hp := hP.graph hs h.late
  have hq := hS.graph hs h.late
  have hi := h.inverse_bound.graph hs h.late
  let B := ContinuousLinearMap.compL ℝ X E E
  have ht := ((hp.add (hq.bilin hd h.late B) h.late).bilin hi h.late B.flip).linear h.late
    (-ContinuousLinearMap.id ℝ (X →L[ℝ] E))
  exact ht.congr (h.near.mono fun _ h => h.mono fun _ h => (h.wirtinger I J).symm)

variable {G : α → X × E → E}
theorem defect
    (hG : ∀ᶠ a in l,∀ᶠ z in 𝓝 (P a),DifferentiableAt ℝ (G a) z ∧
      comm I J (dp (G a) z) = 0 ∧ comm J J (ds (G a) z) = 0)
    (he : JetLoss l V W (N+1) (fun a => K a-G a) P) :
    JetLoss l V W N (fun a => comm I J ∘ fderiv ℝ (s a)) x := by
  have hf : ∀ᶠ a in l,∀ᶠ z in 𝓝 (P a),DifferentiableAt ℝ (K a) z :=
    h.field.regular.mono fun _ hh => (hh.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  let T₁ := (commOp I J).comp ((ContinuousLinearMap.compL ℝ X (X × E) E).flip (ContinuousLinearMap.inl ℝ X E))
  let T₂ := (commOp J J).comp ((ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E))
  have hd := he.diff
  apply h.commutator I J
  · apply (hd.linear h.late T₁).congr
    filter_upwards [hf,hG] with a hf hg
    filter_upwards [hf,hg] with z hf hg
    change T₁ (fderiv ℝ (K a - G a) z) = T₁ (fderiv ℝ (K a) z)
    rw [fderiv_sub hf hg.1,map_sub,sub_eq_self]
    exact hg.2.1
  apply (hd.linear h.late T₂).congr
  filter_upwards [hf,hG] with a hf hg
  filter_upwards [hf,hg] with z hf hg
  change T₂ (fderiv ℝ (K a - G a) z) = T₂ (fderiv ℝ (K a) z)
  rw [fderiv_sub hf hg.1,map_sub,sub_eq_self]
  exact hg.2.2

end JetRoot
end Hilbert16.Flags

