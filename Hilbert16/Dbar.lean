module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-! The Wirtinger derivative ∂/∂z̄ in the convention of §§5–6. -/

namespace Hilbert16.CauchyGreen

open Complex

noncomputable def dbar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 + I * fderiv ℝ F z I) / 2

theorem continuousOn_dbar {Ω : Set ℂ} {F : ℂ → ℂ} (ho : IsOpen Ω) (h : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (dbar F) Ω := by
  have hd := h.continuousOn_fderiv_of_isOpen ho le_rfl
  unfold dbar
  fun_prop

theorem dbar_mul {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbar (fun v => F v * G v) z = F z * dbar G z + G z * dbar F z := by
  have h := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => F v * G v) z = _ at h
  unfold dbar
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dbar_eq_zero {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) : dbar F z = 0 := by
  have h := (hF.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold dbar
  rw [h]
  change (fderiv ℂ F z 1 + I * fderiv ℂ F z I) / 2 = 0
  have hi : fderiv ℂ F z I = I * fderiv ℂ F z 1 := by
    simpa using (fderiv ℂ F z).map_smul I 1
  rw [hi, ← mul_assoc, I_mul_I]
  simp

end Hilbert16.CauchyGreen
