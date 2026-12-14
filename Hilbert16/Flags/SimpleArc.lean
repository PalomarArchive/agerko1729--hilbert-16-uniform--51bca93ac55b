module

public import Hilbert16.Flags.ArcSolution
public import Hilbert16.Flags.RootPerturb

@[expose] public section

/-! A simple complex root of a field real on the
real slice continues there with real Taylor coefficients. -/

noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.Complexify
variable {f : ℂ → ℂ} {u : ℝ}

theorem real_jet (ha : AnalyticAt ℂ f u) (hr : ∀ᶠ s : ℝ in 𝓝 u,(f s).im = 0) (j : ℕ) :
    (iteratedDeriv j f (u:ℂ)).im = 0 := by
  have hd : ContDiffAt ℝ j (f ∘ ofReal) u :=
    ((ha.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _)).contDiffAt
  have hh : iteratedDeriv j (imCLM ∘ (f ∘ ofReal)) u = (iteratedDeriv j (f ∘ ofReal) u).im := by
    rw [iteratedDeriv_eq_iteratedFDeriv,imCLM.iteratedFDeriv_comp_left hd le_rfl]
    rfl
  have hs (s : ℝ) : HasDerivAt ofReal 1 s := ofRealCLM.hasDerivAt
  rw [iteratedDeriv_line hs ha,one_pow,one_mul] at hh
  change imCLM ∘ (f ∘ ofReal) =ᶠ[𝓝 u] 0 at hr
  rw [← hh,hr.iteratedDeriv_eq];simp

lemma recover {z : ℂ} (h : z.im = 0) : (z.re:ℂ) = z :=
  Complex.ext rfl h.symm

variable {H : ℂ × ℂ → ℂ}
theorem simple_arc (ha : AnalyticAt ℂ H ((u:ℂ),0)) (hz : H (u,0) = 0)
    (hd : deriv (fun t => H (u,t)) 0 ≠ 0)
    (hr : ∀ᶠ x : ℝ × ℝ in 𝓝 (u,0),(H (x.1,x.2)).im = 0) :
    ∃ g : ℂ → ℂ,g u = 0 ∧ AnalyticAt ℂ g u ∧ (∀ᶠ s in 𝓝 (u:ℂ),H (s,g s) = 0) ∧
      ∀ᶠ s : ℝ in 𝓝 u,(g s).im = 0 := by
  obtain ⟨r,hr',g,h₀,hg,hu⟩ := Transfer.RootContour.simple_implicit ha hz hd one_pos
  let F := fun x : ℝ × ℝ => (H (x.1,x.2)).re
  have hf : AnalyticAt ℝ F (u,0) := (reCLM.analyticAt _).comp
    ((ha.restrictScalars (𝕜 := ℝ)).comp_of_eq
      (((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)) rfl)
  have hv : AnalyticAt ℂ (fun t => H (u,t)) 0 := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hr'' := ((tendsto_const_nhds (x := u)).prodMk_nhds tendsto_id).eventually hr
  have ht := real_jet (u := 0) hv hr'' 1
  simp only [ofReal_zero,iteratedDeriv_one] at ht
  have he : deriv (fun t => F (u,t)) 0 ≠ 0 := by
    have hh := hv.differentiableAt.hasDerivAt.real_of_complex (z := 0)
    intro he
    apply hd
    rw [← recover ht]
    exact Complex.ofReal_eq_zero.mpr (hh.deriv.symm.trans he)
  have hi : (fderiv ℝ F (u,0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [← (hf.differentiableAt.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right u (0:ℝ))).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ he), by
      ext
      change (1:ℝ)*deriv (fun t => F (u,t)) 0 = _
      rw [one_mul];rfl⟩
  have hc : ContDiffAt ℝ ⊤ F (u,0) := hf.contDiffAt
  let v := hc.implicitFunction top_ne_bot hi
  have hq : v u = 0 := hc.implicitFunction_apply_self top_ne_bot hi
  have hv : Tendsto v (𝓝 u) (𝓝 0) := hq ▸ (hc.contDiffAt_implicitFunction top_ne_bot hi).continuousAt.tendsto
  have hj := continuous_ofReal.continuousAt.tendsto.comp hv
  refine ⟨g,h₀,hg,hu.mono fun _ h => h.zero,?_⟩
  filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually hu,(tendsto_id.prodMk_nhds hv).eventually hr,
    hc.eventually_apply_implicitFunction top_ne_bot hi,hj.eventually (ball_mem_nhds _ hr'.1)] with s hu hr he hm
  have hh : H (s,v s) = 0 := Complex.ext (he.trans (congrArg re hz)) hr
  rw [← hu.unique _ (ball_subset_closedBall hm) hh]
  rfl

end Hilbert16.Flags.Complexify


