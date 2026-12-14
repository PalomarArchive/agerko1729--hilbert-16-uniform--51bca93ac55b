module

public import Hilbert16.Gluing.Interpolation
public import Hilbert16.CauchyGreen.Mixed

@[expose] public section

/-! Pointwise norm for a real jet of order one and the
Wirtinger derivative of a smooth composition. -/

noncomputable section
open Filter Function Set Complex Topology
namespace Hilbert16.CauchyGreen

variable {f g : ℂ → ℂ} {z : ℂ}

def jetNorm (f : ℂ → ℂ) (z : ℂ) := ‖f z‖+‖fderiv ℝ f z‖

lemma jetNorm_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ jetNorm f z := add_nonneg (norm_nonneg _) (norm_nonneg _)
lemma val_le_jetNorm (f : ℂ → ℂ) (z : ℂ) : ‖f z‖ ≤ jetNorm f z := le_add_of_nonneg_right (norm_nonneg _)
lemma deriv_le_jetNorm (f : ℂ → ℂ) (z : ℂ) : ‖fderiv ℝ f z‖ ≤ jetNorm f z := le_add_of_nonneg_left (norm_nonneg _)
lemma iterated_le_jetNorm (f : ℂ → ℂ) (z : ℂ) (k : ℕ) (hk : k ≤ 1) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ jetNorm f z := by
  rcases (by omega : k=0 ∨ k=1) with rfl|rfl
  · rw [norm_iteratedFDeriv_zero]; exact val_le_jetNorm _ _
  rw [norm_iteratedFDeriv_one]; exact deriv_le_jetNorm _ _

lemma jetNorm_congr (he : f =ᶠ[𝓝 z] g) : jetNorm f z = jetNorm g z := by
  simp only [jetNorm,he.eq_of_nhds,he.fderiv_eq]

lemma jetNorm_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    jetNorm (fun w => f w+g w) z ≤ jetNorm f z + jetNorm g z := by
  unfold jetNorm
  rw [fderiv_fun_add hf hg]
  exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq (by ring)

lemma jetNorm_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    jetNorm (fun w => f w*g w) z ≤ jetNorm f z * jetNorm g z := by
  unfold jetNorm
  rw [norm_mul,fderiv_fun_mul hf hg]
  have he := norm_add_le (f z • fderiv ℝ g z) (g z • fderiv ℝ f z)
  rw [norm_smul,norm_smul] at he
  nlinarith only [he,mul_nonneg (norm_nonneg (fderiv ℝ f z)) (norm_nonneg (fderiv ℝ g z))]

lemma calc_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    fderiv ℝ (g ∘ f) z = deriv g (f z) • fderiv ℝ f z := by
  have he := (hg.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  rw [he.fderiv]
  ext w
  change fderiv ℂ g (f z) (fderiv ℝ f z w) = deriv g (f z) * fderiv ℝ f z w
  rw [fderiv_eq_smul_deriv,smul_eq_mul,mul_comm]

lemma jetNorm_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    jetNorm (g ∘ f) z = ‖g (f z)‖ + ‖deriv g (f z)‖ * ‖fderiv ℝ f z‖ := by
  rw [jetNorm,calc_comp hf hg,norm_smul,comp_apply]

lemma dbar_analytic_comp (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    dbar (g ∘ f) z = deriv g (f z) * dbar f z := by
  simp only [dbar,calc_comp hf hg,smul_apply,smul_eq_mul]
  ring

lemma dbar_jet_comp (hf : ContDiffAt ℝ 2 f z) (hg : AnalyticAt ℂ g (f z)) :
    jetNorm (dbar (g ∘ f)) z ≤ jetNorm (deriv g ∘ f) z * jetNorm (dbar f) z := by
  have he : dbar (g ∘ f) =ᶠ[𝓝 z] fun w => deriv g (f w) * dbar f w := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually hg.eventually_analyticAt] with w hw hg
    exact dbar_analytic_comp (hw.differentiableAt (by norm_num)) hg.differentiableAt
  rw [jetNorm_congr he]
  exact jetNorm_mul ((hg.deriv.differentiableAt.restrictScalars ℝ).comp z (hf.differentiableAt (by norm_num)))
    ((dbar_contDiffAt (n := 1) hf).differentiableAt one_ne_zero)

lemma dbar_jet_zero (hf : AnalyticAt ℂ f z) : jetNorm (dbar f) z = 0 := by
  have he : dbar f =ᶠ[𝓝 z] fun _ => 0 := hf.eventually_analyticAt.mono fun _ hh => dbar_eq_zero hh.differentiableAt
  rw [jetNorm_congr he]; simp [jetNorm]

lemma norm_dbar (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h := norm_add_le (fderiv ℝ f z 1) (I*fderiv ℝ f z I)
  have h₁ := (fderiv ℝ f z).le_opNorm 1
  have h₂ := (fderiv ℝ f z).le_opNorm I
  simp only [norm_mul,norm_I,norm_one,one_mul,mul_one] at h h₁ h₂
  rw [dbar,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  linarith

lemma dbar_jet_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    jetNorm (dbar (fun w => f w+g w)) z ≤ jetNorm (dbar f) z + jetNorm (dbar g) z := by
  have he : dbar (fun w => f w+g w) =ᶠ[𝓝 z] fun w => dbar f w + dbar g w := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with w hw hh
    exact Gluing.dbar_add (hw.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))
  rw [jetNorm_congr he]
  exact jetNorm_add ((dbar_contDiffAt (n := 1) hf).differentiableAt one_ne_zero)
    ((dbar_contDiffAt (n := 1) hg).differentiableAt one_ne_zero)

lemma opNorm_vertical (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z I‖ + 2*‖dbar f z‖ := by
  let F := fderiv ℝ f z
  refine F.opNorm_le_bound (by positivity) fun w => ?_
  have he : w = w.re • (1:ℂ) + w.im • I := by
    simpa only [real_smul,mul_one] using (re_add_im w).symm
  have hw : F w = w*(-I*F I) + (2:ℂ)*w.re*dbar f z := by
    conv_lhs => rw [he,map_add,map_smul,map_smul]
    change _ = _ + _*((F 1+I*F I)/2)
    simp only [real_smul]
    linear_combination -I*F I*(re_add_im w) + w.im*F I*I_sq
  rw [hw]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_neg,norm_I,one_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_real,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right (abs_re_le_norm w) (norm_nonneg (dbar f z))]
end Hilbert16.CauchyGreen
