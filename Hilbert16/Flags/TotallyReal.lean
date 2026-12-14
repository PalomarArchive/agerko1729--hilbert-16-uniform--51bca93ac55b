module

public import Hilbert16.Flags.AxisComplex

@[expose] public section

/-! Holomorphic uniqueness on the independent real slice. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Complexify
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def project (p : ℂ →L[ℝ] ℝ) : ComplexSpace E →L[ℝ] E :=
  (realCoords E).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i => p.comp (ContinuousLinearMap.proj i))

@[simp] lemma project_re (y : E) : project E Complex.reCLM (incline E y) = y :=
  (realCoords E).symm_apply_apply y

@[simp] lemma project_im (y : E) : project E Complex.imCLM (incline E y) = 0 :=
  map_zero (realCoords E).symm

def line (w : ComplexSpace E) (t : ℂ) :=
  incline E (project E Complex.reCLM w) + t • incline E (project E Complex.imCLM w)

lemma line_real (w : ComplexSpace E) (t : ℝ) :
    line E w t = incline E (project E Complex.reCLM w + t • project E Complex.imCLM w) := by
  rw [map_add,map_smul]; rfl

@[simp] lemma line_I (w : ComplexSpace E) : line E w Complex.I = w := by
  ext i
  simp [line,project,incline]
  rw [mul_comm,Complex.re_add_im]

variable {E}
theorem uniqueness {y : E} {F : ComplexSpace E → ℂ}
    (hf : AnalyticAt ℂ F (incline E y)) (he : F ∘ incline E =ᶠ[𝓝 y] 0) :
    F =ᶠ[𝓝 (incline E y)] 0 := by
  have hc : Continuous (uncurry (line E)) := by unfold uncurry line; fun_prop
  have hr : ∀ᶠ w in 𝓝 (incline E y), ∀ t ∈ closedBall (0:ℂ) 2, AnalyticAt ℂ F (line E w t) := by
    refine Transfer.CompactJet.uniform (closedBall (0:ℂ) 2) (fun t _ => ?_)
    have ht := (hc.tendsto (incline E y,t))
    simp only [uncurry,line,project_re,project_im,map_zero,smul_zero,add_zero] at ht
    exact ht.eventually hf.eventually_analyticAt
  have ht := (project E Complex.reCLM).continuous.tendsto (incline E y)
  rw [project_re] at ht
  filter_upwards [hr,ht.eventually (eventually_eventually_nhds.mpr he)] with w hw ht
  let g := F ∘ line E w
  have ha : AnalyticOnNhd ℂ g (closedBall 0 2) := fun _ hu =>
    (hw _ hu).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  let P := fun t : ℝ => project E Complex.reCLM w + t • project E Complex.imCLM w
  have hh : Tendsto P (𝓝 0) (𝓝 (project E Complex.reCLM w)) := by
    have hp : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
    simpa [P] using hp.tendsto 0
  have hz : ∀ᶠ t : ℝ in 𝓝 0, g t = 0 := by
    filter_upwards [hh.eventually ht] with t ht
    rw [show g t = F (line E w t) from rfl,line_real]
    exact ht
  have hi : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin (fun _ ht => Complex.ofReal_ne_zero.mpr ht)⟩
  have hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), g t = 0 := hi.frequently ((hz.filter_mono nhdsWithin_le_nhds).frequently)
  have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (by norm_num)) hv (show Complex.I ∈ closedBall 0 2 by simp)
  simpa [g] using he

end Hilbert16.Flags.Complexify


