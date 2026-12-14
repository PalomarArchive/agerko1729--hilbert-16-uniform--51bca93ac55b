module

public import Hilbert16.Flags.StageRecedes
public import Hilbert16.Flags.LayerDamping

@[expose] public section

/-! Along a scalar displacement the entire Wirtinger defect of
an analytic background comes from that displacement. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Complexify CauchyGreen
variable {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {w : ι → ℂ} {s : ℂ → ℂ}
  {F : (ι → ℂ) → ℂ} {z : ℂ}

lemma dbar_scalar_shift (hφ : DifferentiableAt ℂ φ z) (hs : DifferentiableAt ℝ s z)
    (hF : DifferentiableAt ℂ F (prolong φ w s z)) :
    dbar (F ∘ prolong φ w s) z = fderiv ℂ F (prolong φ w s z) w * dbar s z := by
  let J := fderiv ℂ F (prolong φ w s z)
  have he (t : ℂ) : fderiv ℝ (F ∘ prolong φ w s) z t =
      t*J (fderiv ℂ φ z 1) + fderiv ℝ s z t * J w := by
    have hf := (hφ.hasFDerivAt.restrictScalars ℝ).add (hs.hasFDerivAt.smul_const w)
    have hd := (hF.hasFDerivAt.restrictScalars ℝ).comp z hf
    have hu : fderiv ℝ (F ∘ prolong φ w s) z t = J (fderiv ℂ φ z t + fderiv ℝ s z t • w) :=
      congrArg (fun a => a t) hd.fderiv
    have hh : fderiv ℂ φ z t = t • fderiv ℂ φ z 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hu,hh,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [dbar,dbar,he,he]
  change _ = J w * _
  ring_nf
  rw [Complex.I_sq]
  ring

lemma scalar_clm {p : ι → ℂ} (hF : AnalyticAt ℂ F p) (w : ι → ℂ) :
    AnalyticAt ℂ (fun u => fderiv ℂ F u w) p :=
  ((ContinuousLinearMap.apply ℂ ℂ w).analyticAt _).comp hF.fderiv

lemma jet_scalar_shift (hφ : AnalyticAt ℂ φ z) (hs : ContDiffAt ℝ 2 s z)
    (hF : AnalyticAt ℂ F (prolong φ w s z)) :
    jetNorm (dbar (F ∘ prolong φ w s)) z ≤ jetNorm (fun u => fderiv ℂ F (prolong φ w s u) w) z * defectSize 1 s z := by
  have hY : ContDiffAt ℝ 2 (prolong φ w s) z := hφ.restrictScalars.contDiffAt.add (hs.smul contDiffAt_const)
  have he : dbar (F ∘ prolong φ w s) =ᶠ[𝓝 z] fun u => fderiv ℂ F (prolong φ w s u) w * dbar s u := by
    filter_upwards [hφ.eventually_analyticAt,hs.eventually (by norm_num),hY.continuousAt.eventually hF.eventually_analyticAt]
      with u hφ hs hF
    exact dbar_scalar_shift hφ.differentiableAt (hs.differentiableAt (by norm_num)) hF.differentiableAt
  rw [jetNorm_congr he,defectSize_one]
  exact jetNorm_mul (((scalar_clm hF w).differentiableAt.restrictScalars ℝ).comp z (hY.differentiableAt (by norm_num)))
    ((dbar_contDiffAt (n:=1) hs).differentiableAt one_ne_zero)

variable {β : Type} {m : Filter β} {φ : β → ℂ → ι → ℂ} {s : β → ℂ → ℂ} {z : β → ℂ}
  {y : ι → ℂ}

theorem RecedingJets.scalar_defect (h : RecedingJets m y 2 (fun x => prolong (φ x) w (s x)) z)
    (hs : ∀ᶠ x in m,ContDiffAt ℝ 2 (s x) (z x)) (ha : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (z x))
    (hF : AnalyticAt ℂ F y) :
    ∀ᶠ x in m,jetNorm (dbar (F ∘ prolong (φ x) w (s x))) (z x) ≤ (‖fderiv ℂ F y w‖+1)*defectSize 1 (s x) (z x) := by
  have hh := h.comp (scalar_clm hF w).restrictScalars.contDiffAt
  have ht := hh.value.norm.add (hh.jets 1 Nat.one_pos one_le_two)
  simp only [norm_iteratedFDeriv_one,add_zero] at ht
  filter_upwards [hs,ha,h.value.eventually hF.eventually_analyticAt,ht.eventually_le_const (lt_add_one _)] with x hs ha hF ht
  exact (jet_scalar_shift ha hs hF).trans (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end Hilbert16.Flags

