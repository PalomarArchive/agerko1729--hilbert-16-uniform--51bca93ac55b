module

public import Hilbert16.Flags.ZoneSamples

@[expose] public section

/-! Equality on the tested cores determines the
transverse derivative at every receding real center. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β Y ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (b : Fin (n+1) → Y → ℂ) (v : Point n Y) {z : Point n Y}

theorem flow_analytic (hg : ∀ i,L.dep i → AnalyticAt ℂ (b i) z.2) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.flow b v i) z := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · rw [funext (L.flow_dep b v hi)]
      let p := ContinuousLinearMap.apply ℂ ℂ v.2
      have ht : AnalyticAt ℂ (fun t : Point n Y => fderiv ℂ (b i) t.2 v.2) z :=
        ((p.analyticAt _).comp (hg _ hi).fderiv).comp_of_eq analyticAt_snd rfl
      refine (((ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst).mul
        ((Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ht)
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul];exact analyticAt_const
      exact analyticAt_const.mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi)))
    rw [funext (L.flow_free b v hi)];exact analyticAt_const

theorem forced_analytic [CompleteSpace Y] {F : Point n Y → ℂ} (hg : ∀ i,L.dep i → AnalyticAt ℂ (b i) z.2)
    (hf : AnalyticAt ℂ F z) : AnalyticAt ℂ (L.forced b v F) z :=
  ((hf.fderiv.contDiffAt (n := ⊤)).clm_apply (((AnalyticAt.pi fun i => L.flow_analytic b v hg i).prod analyticAt_const).contDiffAt)).analyticAt

variable {L} [l.NeBot] {B : ℝ} {y w : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {F G : Point n (ι → ℂ) → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

theorem ArcCenters.forced_agree (P : L.ArcCenters m B y) (w : ι → ℝ)
    (ha : ∀ᶠ p in L.interiorFilter bg (lift y),AnalyticAt ℂ F p ∧ AnalyticAt ℂ G p)
    (he : F =ᶠ[L.interiorFilter bg (lift y)] G) :
    L.forced bg (0,lift w) F ∘ P.center bg =ᶠ[m] L.forced bg (0,lift w) G ∘ P.center bg := by
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp (((P.varied w).interior hg hs).eventually he)
  filter_upwards [(P.interior hg hs).eventually ha,hS,near_background hg ((analytic_lift y).continuousAt.tendsto.comp P.near)]
    with x ha hx hg
  let z := P.center bg x
  have hv : L.trialPoint bg (lift w) z 0 = z := by unfold z center base; rw [L.joint_trial,zero_smul,add_zero]
  have hd (f : Point n (ι → ℂ) → ℂ) (hf : AnalyticAt ℂ f z) :
      HasDerivAt (fun s : ℝ => L.trialField bg (lift w) f z s) (L.forced bg (0,lift w) f z) 0 := by
    have hh := L.trial_deriv bg (lift w) (w := z) (F := f) (t := 0) (by rw [hv];exact hg) (by rwa [hv])
    rw [hv] at hh
    exact hh.comp_ofReal (z := 0)
  have hi : (fun s : ℝ => L.trialField bg (lift w) F z s) =ᶠ[𝓝 0] (fun s : ℝ => L.trialField bg (lift w) G z s) := by
    filter_upwards [hT] with s hs
    simp only [trialField,z,center,base,L.joint_trial,← lift_move]
    exact h (show (x,s) ∈ S ×ˢ T from ⟨hx,hs⟩)
  exact (hd F ha.1).unique ((hd G ha.2).congr_of_eventuallyEq hi)

end Hilbert16.Flags.Layout



