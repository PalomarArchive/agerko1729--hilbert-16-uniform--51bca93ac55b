module

public import Hilbert16.Flags.ScalarDefect

@[expose] public section

/-! Wirtinger defect of a holomorphic function evaluated
on a finite vector of receding inputs. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Complexify CauchyGreen
variable {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {g : (ι → ℂ) → ℂ} {z : ℂ}
open scoped Classical

lemma dbar_vector (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    dbar (g ∘ f) z = ∑ i, fderiv ℂ g (f z) (Pi.single i 1) * dbar (fun w => f w i) z := by
  let J := fderiv ℂ g (f z)
  let H := fderiv ℝ f z
  let v := fun i => dbar (fun w => f w i) z
  have hd (i) (t) : fderiv ℝ (fun w => f w i) z t = H t i :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv) t
  have he : v = (2:ℂ)⁻¹ • (H 1 + I • H I) := by
    ext i
    simp only [v,dbar,hd,Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_inv_mul]
  have hv : dbar (g ∘ f) z = J v := by
    rw [he,map_smul,map_add,map_smul,dbar,((hg.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt).fderiv]
    exact div_eq_inv_mul _ _
  have hu : v = ∑ i, v i • (Pi.single i 1 : ι → ℂ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv,hu,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).trans (mul_comm _ _)

omit [Fintype ι] in
private lemma jet_sum (k : Finset ι) (p : ι → ℂ → ℂ) (hp : ∀ i,DifferentiableAt ℝ (p i) z) :
    jetNorm (fun w => ∑ i ∈ k,p i w) z ≤ ∑ i ∈ k,jetNorm (p i) z := by
  induction k using Finset.induction with
  | empty => simp [jetNorm]
  | insert i k hi ih =>
    simp only [Finset.sum_insert hi]
    exact (jetNorm_add (hp i) (DifferentiableAt.fun_sum fun i _ => hp i)).trans (add_le_add_right ih _)

lemma jet_vector (hf : ContDiffAt ℝ 2 f z) (hg : AnalyticAt ℂ g (f z)) :
    jetNorm (dbar (g ∘ f)) z ≤ ∑ i, jetNorm (fun w => fderiv ℂ g (f w) (Pi.single i 1)) z *
      jetNorm (dbar (fun w => f w i)) z := by
  let u := fun i w => fderiv ℂ g (f w) (Pi.single i 1)
  let v := fun i => dbar (fun w => f w i)
  have he : dbar (g ∘ f) =ᶠ[𝓝 z] fun w => ∑ i,u i w * v i w := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually hg.eventually_analyticAt] with w hf hg
    exact dbar_vector (hf.differentiableAt (by norm_num)) hg.differentiableAt
  have hu (i) : DifferentiableAt ℝ (u i) z :=
    ((scalar_clm hg _).differentiableAt.restrictScalars ℝ).comp z (hf.differentiableAt (by norm_num))
  have hv (i) : DifferentiableAt ℝ (v i) z :=
    (dbar_contDiffAt (n:=1) (contDiffAt_pi.mp hf i)).differentiableAt one_ne_zero
  rw [jetNorm_congr he]
  exact (jet_sum Finset.univ (fun i w => u i w * v i w) (fun i => (hu i).mul (hv i))).trans
    (Finset.sum_le_sum (fun i _ => jetNorm_mul (hu i) (hv i)))

variable {β : Type} {m : Filter β} {F : β → ℂ → ι → ℂ} {x : β → ℂ} {t : ι → ℂ}

theorem RecedingJets.vector_defect (h : RecedingJets m t 2 F x) (hg : AnalyticAt ℂ g t) :
    ∃ C > 0, ∀ᶠ a in m,∀ M ≥ 0,(∀ j,jetNorm (dbar (fun z => F a z j)) (x a) ≤ M) →
      jetNorm (dbar (g ∘ F a)) (x a) ≤ C*M := by
  let c := fun i => ‖fderiv ℂ g t (Pi.single i 1)‖+1
  have hu (i) : ∀ᶠ a in m,jetNorm (fun z => fderiv ℂ g (F a z) (Pi.single i 1)) (x a) ≤ c i := by
    have hh := h.comp (scalar_clm hg (Pi.single i 1)).restrictScalars.contDiffAt
    have ht := hh.value.norm.add (hh.jets 1 Nat.one_pos one_le_two)
    simp only [norm_iteratedFDeriv_one,add_zero] at ht
    exact ht.eventually_le_const (lt_add_one _)
  refine ⟨(∑ i,c i)+1,by unfold c;positivity,?_⟩
  filter_upwards [h.smooth,h.value.eventually hg.eventually_analyticAt,eventually_all.mpr hu] with a hf hg hu M hp hM
  refine (jet_vector hf hg).trans ?_
  calc
    _ ≤ ∑ i,c i * M := Finset.sum_le_sum fun i _ => mul_le_mul (hu i) (hM i) (jetNorm_nonneg _ _) (by unfold c;positivity)
    _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right (lt_add_one _).le hp

end Hilbert16.Flags
