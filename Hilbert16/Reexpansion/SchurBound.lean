module

public import Hilbert16.Reexpansion.Schur

@[expose] public section

/-! Norm and power estimates for the inverse block (§8.7). -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Block E)

def bound := 1 + ‖old L‖ * ‖L‖

theorem bound_pos : 0 < bound L := by unfold bound; positivity

theorem tangent_bound : ‖tangent L‖ ≤ bound L := by
  rw [tangent,Prod.norm_def,norm_neg,norm_one]
  have h : ‖(L (0,1)).1‖ ≤ ‖L‖ := by
    simpa using (norm_fst_le _).trans (L.le_opNorm (0,1))
  exact max_le (((old L).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)))
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem norm_bound : ‖restore L‖ ≤ ‖old L‖ + |(sigma L)⁻¹| * bound L ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let z : E × ℝ := (old L v.1,0)
  have hz : ‖z‖ ≤ ‖old L‖ * ‖v‖ := by
    simp only [z,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact ((old L).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  have hu : ‖(L z).2‖ ≤ ‖L‖ * (‖old L‖ * ‖v‖) :=
    (norm_snd_le _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  have hv : |v.2 - (L z).2| ≤ bound L * ‖v‖ := by
    apply ((norm_sub_le _ _).trans (add_le_add (norm_snd_le v) hu)).trans_eq
    unfold bound
    ring
  rw [evaluate]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,div_eq_inv_mul,abs_mul,add_mul]
  apply add_le_add hz
  calc
    _ ≤ |(sigma L)⁻¹| * (bound L * ‖v‖) * bound L := mul_le_mul
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (tangent_bound L)
      (norm_nonneg _) (by have := bound_pos L; positivity)
    _ = _ := by ring

variable {ι : Type*} {l : Filter ι} {D : Floor l} {T : ι → Block E}

theorem controlled (hu : ∀ᶠ i in l, IsUnit (left (T i))) (h₁ : D.Moderate T)
    (h₂ : D.Moderate (old ∘ T)) (h₃ : D.Visible (sigma ∘ T)) :
    (∀ᶠ i in l, IsUnit (T i)) ∧ D.Moderate (Ring.inverse ∘ T) := by
  have h := (hu.and h₃.nonzero).mono fun i hi => inverse hi.1 hi.2
  refine ⟨h.mono fun _ hi => hi.1,?_⟩
  have mul {f g : ι → ℝ} (hf : D.Moderate f) (hg : D.Moderate g) :
      D.Moderate (fun i => f i * g i) :=
    hf.product hg (Eventually.of_forall fun _ => (norm_mul _ _).le)
  have hb : D.Moderate (bound ∘ T) := (Floor.moderate_const 1).add (mul h₂.norm h₁.norm)
  apply (h₂.norm.add (mul h₃.inverse.norm (mul hb hb))).of_le
  filter_upwards [h] with i hi
  change ‖Ring.inverse (T i)‖ ≤ |‖old (T i)‖ + |(sigma (T i))⁻¹| * (bound (T i) * bound (T i))|
  rw [hi.2,← pow_two]
  exact (norm_bound _).trans (le_abs_self _)

end Hilbert16.Reexpansion.Schur
