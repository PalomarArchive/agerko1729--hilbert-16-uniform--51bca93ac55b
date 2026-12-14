module

public import Hilbert16.Reexpansion.Control

@[expose] public section

/-!
# Inversion of the lifted coordinate block (§§8.5–8.7)

The transverse tangent is computed with the old output
fixed, using only the already known horizontal inverse.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Block (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E × ℝ) →L[ℝ] (E × ℝ)
variable (L : Block E)

def left : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _))
def old := Ring.inverse (left L)
def tangent := (- old L (L (0,1)).1,(1:ℝ))
def sigma := (L (tangent L)).2

def horizontal : Block E :=
  (ContinuousLinearMap.inl ℝ _ _).comp ((old L).comp (ContinuousLinearMap.fst ℝ _ _))

def residual : (E × ℝ) →L[ℝ] ℝ :=
  (sigma L)⁻¹ • ((ContinuousLinearMap.snd ℝ _ _).comp (1-L*horizontal L))

def restore : Block E := horizontal L + (residual L).smulRight (tangent L)

theorem evaluate (v) : restore L v = (old L v.1,0) +
    ((v.2 - (L (old L v.1,0)).2) / sigma L) • tangent L := by
  rw [div_eq_inv_mul]
  rfl

variable {L} (hu : IsUnit (left L))
include hu

theorem left_old (v) : (L (old L v,0)).1 = v :=
  congrArg (fun h : E →L[ℝ] E => h v) (Ring.mul_inverse_cancel _ hu)

theorem old_left (v) : old L (L (v,0)).1 = v :=
  congrArg (fun h : E →L[ℝ] E => h v) (Ring.inverse_mul_cancel _ hu)

theorem fixed : L (tangent L) = (0,sigma L) := by
  refine Prod.ext ?_ (by rfl)
  rw [show tangent L = (0,1) - (old L (L (0,1)).1,0) by simp [tangent],map_sub]
  change (L (0,1)).1 - (L (old L (L (0,1)).1,0)).1 = 0
  rw [left_old hu,sub_self]

theorem split (v : E × ℝ) : v = (old L (L v).1,0) + v.2 • tangent L := by
  have he : v = (v.1,0) + v.2 • (0,1) := by ext <;> simp
  have h : old L (L v).1 = v.1 + v.2 • old L (L (0,1)).1 := by
    nth_rw 1 [he]
    rw [map_add,map_smul]
    change old L ((L (v.1,0)).1 + v.2 • (L (0,1)).1) = _
    rw [map_add,map_smul,old_left hu]
  rw [h]
  ext <;> simp [tangent]

theorem right (hs : sigma L ≠ 0) : L * restore L = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change L (restore L v) = v
  rw [evaluate,map_add,map_smul,fixed hu]
  exact Prod.ext (by simp [left_old hu]) (by simp [hs])

theorem back (hs : sigma L ≠ 0) : restore L * L = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change restore L (L v) = v
  have he := congrArg (Prod.snd ∘ L) (split hu v)
  simp only [comp_apply,map_add,map_smul,fixed hu] at he
  change (L v).2 = (L (old L (L v).1,0)).2 + v.2 * sigma L at he
  rw [evaluate,he,add_sub_cancel_left,mul_div_cancel_right₀ _ hs]
  exact (split hu v).symm

theorem inverse (hs : sigma L ≠ 0) : IsUnit L ∧ Ring.inverse L = restore L := by
  let u : (Block E)ˣ := ⟨L,restore L,right hu hs,back hu hs⟩
  exact ⟨⟨u,rfl⟩,Ring.inverse_unit u⟩

end Hilbert16.Reexpansion.Schur
