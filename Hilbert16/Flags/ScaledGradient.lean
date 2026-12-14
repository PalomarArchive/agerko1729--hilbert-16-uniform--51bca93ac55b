module

public import Hilbert16.Flags.DiscGradient
public import Hilbert16.Flags.TrialDiscs

@[expose] public section

/-! The defect in the gradient estimate is stable
under translations and shrinking the disc. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {F : ℂ → ℂ} {z w : ℂ} {r : ℝ}

def translate (z : ℂ) (r : ℝ) (w : ℂ) := z + r • w

lemma translate_deriv (h : DifferentiableAt ℝ F (translate z r w)) :
    fderiv ℝ (F ∘ translate z r) w = r • fderiv ℝ F (translate z r w) := by
  have h₁ : HasFDerivAt (translate z r) (r • ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id w).const_smul r).const_add z
  rw [(h.hasFDerivAt.comp w h₁).fderiv]
  ext u; exact map_smul (fderiv ℝ F (translate z r w)) r u

lemma translate_dbar (h : DifferentiableAt ℝ F (translate z r w)) :
    dbar (F ∘ translate z r) w = r • dbar F (translate z r w) := by
  simp only [dbar,translate_deriv h,smul_apply,real_smul]
  ring

lemma translate_jet (h : ContDiffAt ℝ 2 F (translate z r w)) (hr : r ∈ Icc 0 1) :
    jetNorm (dbar (F ∘ translate z r)) w ≤ r * jetNorm (dbar F) (translate z r w) := by
  have hc : ContDiffAt ℝ 2 (translate z r) w := by unfold translate;fun_prop
  have hd := (dbar_contDiffAt (n:=1) h).differentiableAt one_ne_zero
  have he : dbar (F ∘ translate z r) =ᶠ[𝓝 w] r • (dbar F ∘ translate z r) :=
    (hc.continuousAt.eventually (h.eventually (by norm_num))).mono
      fun _ hh => translate_dbar (hh.differentiableAt (by norm_num))
  rw [jetNorm_congr he,jetNorm,fderiv_const_smul (hd.comp w (hc.differentiableAt (by norm_num))),
    translate_deriv hd,Pi.smul_apply,comp_apply,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hr.1,
    jetNorm,mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hr.2) hr.1) _

def gradient (c : ℂ) := c • ContinuousLinearMap.id ℝ ℂ

theorem gradient_small_disc : ∃ C > (0:ℝ),∀ {F : ℂ → ℂ} {r M E : ℝ} {c z : ℂ},
    r ∈ Ioc 0 1 → ‖z‖ ≤ r →
    (∀ w,‖w‖ ≤ 3*r → ContDiffAt ℝ 2 F w ∧ ‖F w-F 0-w*c‖ ≤ r*M ∧ jetNorm (dbar F) w ≤ E) →
    ‖fderiv ℝ F z - gradient c‖ ≤ M + C*E := by
  obtain ⟨C,hC,hg⟩ := gradient_disc
  refine ⟨C,hC,?_⟩
  intro F r M E c z hr hz h
  let g := fun w : ℂ => F w-F 0-w*c
  let S := translate z r
  have hh (w : ℂ) (hw : ‖w‖ ≤ 3*r) :
      ContDiffAt ℝ 2 g w ∧ ‖g w‖ ≤ r*M ∧ jetNorm (dbar g) w ≤ E := by
    obtain ⟨h₁,h₂,h₃⟩ := h w hw
    have ha : AnalyticAt ℂ (fun w : ℂ => -F 0-w*c) w := by fun_prop
    have he : g = fun w => F w + (-F 0-w*c) := by ext t;unfold g;ring
    have hc : ContDiffAt ℝ 2 g w := by unfold g;fun_prop
    refine ⟨hc,h₂,?_⟩
    rw [he]
    refine (dbar_jet_add h₁ (ha.restrictScalars.contDiffAt)).trans ?_
    rwa [dbar_jet_zero ha,add_zero]
  have ha : ‖fderiv ℝ (g ∘ S) 0‖ ≤ r*M+C*(r*E) := by
    refine hg fun w hw => ?_
    have h₁ : ‖S w‖ ≤ 3*r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hr.1.le]
      nlinarith only [hz,mul_le_mul_of_nonneg_left hw.le hr.1.le]
    obtain ⟨h₁,h₂,h₃⟩ := hh _ h₁
    have hs : ContDiffAt ℝ 2 S w := by unfold S translate;fun_prop
    exact ⟨h₁.comp w hs,h₂,(translate_jet h₁ ⟨hr.1.le,hr.2⟩).trans (mul_le_mul_of_nonneg_left h₃ hr.1.le)⟩
  have hu : ‖z‖ ≤ 3*r := hz.trans (by linarith [hr.1])
  have hv : translate z r 0 = z := by simp [translate]
  have hd : DifferentiableAt ℝ g (translate z r 0) := hv.symm ▸ (hh z hu).1.differentiableAt (by norm_num)
  have hp : HasFDerivAt (fun w : ℂ => w*c) (gradient c) z := by
    have he : (fun w : ℂ => w*c) = gradient c := by ext t;exact mul_comm _ _
    rw [he];exact (gradient c).hasFDerivAt
  have he : fderiv ℝ g z = fderiv ℝ F z - gradient c :=
    ((((h z hu).1.differentiableAt (by norm_num)).hasFDerivAt.sub_const (F 0)).sub hp).fderiv
  rw [show S = translate z r from rfl,translate_deriv hd,hv,he,norm_smul,Real.norm_of_nonneg hr.1.le] at ha
  exact le_of_mul_le_mul_left (ha.trans_eq (by ring)) hr.1

end Hilbert16.Flags.DiscEstimate


