module

public import Hilbert16.Flags.TotallyReal
public import Hilbert16.Flags.LineAgreement

@[expose] public section

/-! Testing every real ordinary direction determines the
holomorphic germ, including when its value at the centre vanishes. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Complexify
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} {f g : ComplexSpace E → ℂ}

def radial (y v : E) (t : ℂ) := incline E y + t • incline E v
@[simp] lemma radial_zero (y v : E) : radial y v 0 = incline E y := by simp [radial]
lemma radial_analytic (y v : E) (z : ℂ) : AnalyticAt ℂ (radial y v) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem radial_unique (hf : AnalyticAt ℂ f (incline E y)) (hg : AnalyticAt ℂ g (incline E y))
    (he : ∀ v,f ∘ radial y v =ᶠ[𝓝 0] g ∘ radial y v) :
    f =ᶠ[𝓝 (incline E y)] g := by
  have hc : Continuous (fun z : E × ℂ => radial y (z.1-y) z.2) := by unfold radial;fun_prop
  have h : ∀ᶠ x in 𝓝 y, ∀ t ∈ closedBall (0:ℂ) 2,
      AnalyticAt ℂ (f-g) (radial y (x-y) t) := by
    refine Transfer.CompactJet.uniform (closedBall (0:ℂ) 2) (fun t _ => ?_)
    have ht := hc.tendsto (y,t)
    rw [show radial y (y-y) t = incline E y by simp [radial]] at ht
    exact ht.eventually (hf.sub hg).eventually_analyticAt
  have hz : (f-g) ∘ incline E =ᶠ[𝓝 y] 0 := by
    filter_upwards [h] with x hx
    have ha : AnalyticOnNhd ℂ ((f-g) ∘ radial y (x-y)) (closedBall 0 2) :=
      fun t ht => (hx t ht).comp (radial_analytic ..)
    have hb := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (mem_closedBall_self (by norm_num)) ((he (x-y)).mono fun _ h => sub_eq_zero.mpr h)
      (show (1:ℂ) ∈ closedBall 0 2 by simp)
    simpa only [comp_apply,radial,one_smul,← map_add,add_sub_cancel,Pi.zero_apply] using hb
  exact (uniqueness (hf.sub hg) hz).mono fun _ h => sub_eq_zero.mp h

end Hilbert16.Flags.Complexify
