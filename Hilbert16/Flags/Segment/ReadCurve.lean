module

public import Hilbert16.Gluing.Interpolation

@[expose] public section

/-! Wirtinger differentiation of a vector-valued curve and
the error of replacing a C¹ readout by a holomorphic one. -/

noncomputable section
open Function Complex Set Filter Topology
namespace Hilbert16.CauchyGreen
variable {E Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]

def wirtinger (f : ℂ → E) (z : ℂ) := (2:ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)

lemma wirtinger_scalar (f : ℂ → ℂ) (z : ℂ) : wirtinger f z = dbar f z := by
  simp only [wirtinger,dbar,smul_eq_mul,div_eq_mul_inv,mul_comm]

variable {f : ℂ → E} {G : E → Z} {z : ℂ}

lemma wirtinger_chain (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ G (f z)) :
    wirtinger (G ∘ f) z = fderiv ℝ G (f z) (wirtinger f z) := by
  have hd := hg.hasFDerivAt.restrictScalars ℝ
  unfold wirtinger
  rw [(hd.comp z hf.hasFDerivAt).fderiv,hd.fderiv]
  change _ = fderiv ℂ G (f z) _
  rw [map_smul,map_add,map_smul]
  rfl

omit [IsScalarTower ℝ ℂ E] in
lemma wirtinger_le (f : ℂ → E) (z : ℂ) : ‖wirtinger f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h := norm_add_le (fderiv ℝ f z 1) (I • fderiv ℝ f z I)
  have h₁ := (fderiv ℝ f z).le_opNorm 1
  have h₂ := (fderiv ℝ f z).le_opNorm I
  simp only [norm_smul,norm_I,norm_one,mul_one,one_mul] at h h₁ h₂
  rw [wirtinger,norm_smul,norm_inv,show ‖(2:ℂ)‖=2 by norm_num]
  linarith

lemma dbar_read_le {G H : E → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ G (f z)) (hh : DifferentiableAt ℂ H (f z)) :
    ‖dbar (G ∘ f) z‖ ≤ ‖fderiv ℝ H (f z)‖ * ‖wirtinger f z‖ +
      ‖fderiv ℝ (G-H) (f z)‖ * ‖fderiv ℝ f z‖ := by
  have ht := hh.restrictScalars ℝ
  have he := hg.sub ht
  have hn : G ∘ f = H ∘ f + (G-H) ∘ f := by funext; simp
  have ha : dbar (H ∘ f + (G-H) ∘ f) z = dbar (H ∘ f) z + dbar ((G-H) ∘ f) z :=
    Gluing.dbar_add (ht.comp z hf) (he.comp z hf)
  rw [hn,ha,← wirtinger_scalar,← wirtinger_scalar,wirtinger_chain hf hh]
  refine (norm_add_le _ _).trans (add_le_add ((fderiv ℝ H _).le_opNorm _) ((wirtinger_le _ _).trans ?_))
  rw [fderiv_comp z he hf]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end Hilbert16.CauchyGreen
