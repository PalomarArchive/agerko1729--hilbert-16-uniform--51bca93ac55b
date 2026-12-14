module

public import Hilbert16.Dbar
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Gluing neighbouring realizations (Definition 5.23)

A branch is required to be smooth only where its cutoff is
not identically zero in a neighbourhood.
-/

noncomputable section
open Filter Complex Topology
namespace Hilbert16.Gluing
open CauchyGreen

variable {f g : ℂ → ℂ} {z : ℂ}

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  unfold dbar
  rw [h.fderiv_eq]

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun v => f v + g v) z = dbar f z + dbar g z := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => f v + g v) z = _ at h
  unfold dbar
  rw [h]
  simp only [add_apply]
  ring

theorem dbar_one_sub (hf : DifferentiableAt ℝ f z) :
    dbar (fun v => 1 - f v) z = - dbar f z := by
  have h := (hf.hasFDerivAt.const_sub 1).fderiv
  unfold dbar
  rw [h]
  simp only [neg_apply]
  ring

theorem dbar_exp (hf : DifferentiableAt ℝ f z) :
    dbar (fun v => exp (f v)) z = exp (f z) * dbar f z := by
  have h := hf.hasFDerivAt.cexp.fderiv
  unfold dbar
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  ring

def glue (χ Z G S : ℂ → ℂ) (z : ℂ) : ℂ :=
  χ z * exp (Z z) * G z + (1 - χ z) * S z

variable {χ Z G S : ℂ → ℂ}

theorem glue_inner (h : χ z = 1) : glue χ Z G S z = exp (Z z) * G z := by
  simp [glue,h]

theorem glue_outer (h : χ z = 0) : glue χ Z G S z = S z := by
  simp [glue,h]

/-- Inputs extended arbitrarily across regions where they are unused. -/
structure JunctionAt (χ Z G S : ℂ → ℂ) (z : ℂ) : Prop where
  cutoff : ContDiffAt ℝ 1 χ z
  inner : (χ =ᶠ[𝓝 z] 0) ∨ (ContDiffAt ℝ 1 Z z ∧ ContDiffAt ℝ 1 G z)
  outer : (χ =ᶠ[𝓝 z] 1) ∨ ContDiffAt ℝ 1 S z

theorem JunctionAt.formula (h : JunctionAt χ Z G S z) :
    ContDiffAt ℝ 1 (glue χ Z G S) z ∧
    dbar (glue χ Z G S) z = χ z * exp (Z z) * dbar G z +
      χ z * exp (Z z) * G z * dbar Z z + (1 - χ z) * dbar S z +
      dbar χ z * (exp (Z z) * G z - S z) := by
  rcases h.inner with hi | ⟨hZ,hG⟩
  · have hv : χ z = 0 := hi.eq_of_nhds
    have hd : dbar χ z = 0 := (dbar_congr hi).trans (dbar_eq_zero (differentiableAt_const _))
    have he : glue χ Z G S =ᶠ[𝓝 z] S := hi.mono fun _ hx => glue_outer hx
    rcases h.outer with ho | hS
    · exact (zero_ne_one (hv.symm.trans ho.eq_of_nhds)).elim
    exact ⟨hS.congr_of_eventuallyEq he,by simp [dbar_congr he,hv,hd]⟩
  have hz := hZ.differentiableAt one_ne_zero
  have hg := hG.differentiableAt one_ne_zero
  rcases h.outer with ho | hS
  · have hv : χ z = 1 := ho.eq_of_nhds
    have hd : dbar χ z = 0 := (dbar_congr ho).trans (dbar_eq_zero (differentiableAt_const _))
    have he : glue χ Z G S =ᶠ[𝓝 z] fun v => exp (Z v) * G v :=
      ho.mono fun _ hx => glue_inner hx
    refine ⟨(hZ.cexp.mul hG).congr_of_eventuallyEq he,?_⟩
    rw [dbar_congr he,dbar_mul hz.cexp hg,dbar_exp hz,hv,hd]
    ring
  have hc := h.cutoff.differentiableAt one_ne_zero
  have hs := hS.differentiableAt one_ne_zero
  have h₁ : ContDiffAt ℝ 1 (fun v => χ v * exp (Z v) * G v) z :=
    (h.cutoff.mul hZ.cexp).mul hG
  have h₂ : ContDiffAt ℝ 1 (fun v => (1-χ v) * S v) z :=
    (contDiffAt_const.sub h.cutoff).mul hS
  refine ⟨h₁.add h₂,?_⟩
  have hce : DifferentiableAt ℝ (fun v => χ v * exp (Z v)) z := hc.mul hz.cexp
  have hcs : DifferentiableAt ℝ (fun v => 1-χ v) z := (differentiableAt_const _).sub hc
  unfold glue
  rw [dbar_add (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero),
    dbar_mul hce hg,dbar_mul hc hz.cexp,dbar_mul hcs hs,dbar_one_sub hc,dbar_exp hz]
  ring

end Hilbert16.Gluing
