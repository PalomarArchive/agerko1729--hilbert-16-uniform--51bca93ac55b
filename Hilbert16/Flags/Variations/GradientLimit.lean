module

public import Hilbert16.Flags.Variations.Surplus
public import Hilbert16.Flags.ScaledGradient

@[expose] public section

/-! Recover the full real differential on the complex plane from
the directional derivatives in the real and imaginary directions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Response
open Implicit DiscEstimate
variable {κ : Type} {l : Filter κ} {U : κ → ℝ} {c : ℂ} {A : κ → ℂ →L[ℝ] ℂ}
    {g : κ → ℂ}

lemma real_columns (B : ℂ →L[ℝ] ℂ) :
    B = B 1 • Complex.ofRealCLM.comp Complex.reCLM +
      B Complex.I • Complex.ofRealCLM.comp Complex.imCLM := by
  ext z
  change B z = B 1*(z.re:ℂ)+B Complex.I*(z.im:ℂ)
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  ring

theorem gradient_of_columns
    (h₁ : Tendsto (fun x => A x 1) l (𝓝 c))
    (h₂ : Tendsto (fun x => A x Complex.I) l (𝓝 (Complex.I*c))) :
    Tendsto A l (𝓝 (gradient c)) := by
  have h := (h₁.smul_const (Complex.ofRealCLM.comp Complex.reCLM)).add
    (h₂.smul_const (Complex.ofRealCLM.comp Complex.imCLM))
  rw [real_columns (gradient c)]
  simp only [DiscEstimate.gradient,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one,mul_comm c Complex.I]
  exact h.congr' (.of_forall fun x => (real_columns (A x)).symm)

lemma gradient_column (d : ℂ) (hu : Tendsto U l atTop) (hg : Tendsto g l (𝓝 c))
    (he : Rate l U 2 (fun x => A x d - d*g x)) :
    Tendsto (fun x => A x d) l (𝓝 (d*c)) := by
  have hz : Tendsto (fun x => A x d - d*g x) l (𝓝 0) := squeeze_zero_norm'
    (he 1 (by norm_num)) (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by norm_num : -(1:ℝ)<0)))
  simpa only [sub_add_cancel,zero_add] using hz.add (hg.const_mul d)

end Hilbert16.Flags.Response



