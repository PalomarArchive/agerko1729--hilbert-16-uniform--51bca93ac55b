module

public import Hilbert16.Flags.SmoothTrials

@[expose] public section

/-! Smooth dependence of the nearest transverse root.
A compact disc excludes other branches near the given
base point. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.nearestZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {K : E × ℂ → ℂ} {a : E} {b : ℂ} {r : ℝ} {N : ℕ}

def choice (K : E × ℂ → ℂ) (z : E) := nearestZero (fun t => K (z,t))

theorem smooth (hN : 0 < N) (hb : ‖b‖ < r) (he : K (a,b) = 0)
    (hu : ∀ t,‖t‖ ≤ r → K (a,t) = 0 → t = b) (hK : ContDiffAt ℝ N K (a,b))
    (hc : ∀ t,‖t‖ ≤ r → ContinuousAt K (a,t))
    (hi : (fderiv ℝ (fun t => K (a,t)) b).IsInvertible) :
    ContDiffAt ℝ N (choice K) a ∧ ∀ᶠ z in 𝓝 a,K (z,choice K z) = 0 := by
  have hn : (N:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hh : fderiv ℝ (fun y => K (a,y)) b = (fderiv ℝ K (a,b)).comp (ContinuousLinearMap.inr ℝ E ℂ) :=
    ((hK.differentiableAt hn).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv
  rw [hh] at hi
  let g := hK.implicitFunction hn hi
  have hg : ContDiffAt ℝ N g a := hK.contDiffAt_implicitFunction hn hi
  have hz : g a = b := hK.implicitFunction_apply_self hn hi
  have hf : ∀ᶠ z in 𝓝 a,K (z,g z) = 0 := (hK.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans he
  have hq : ∀ᶠ z in 𝓝 a,∀ t ∈ closedBall (0:ℂ) r,K (z,t) = 0 → t = g z := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    by_cases h : t = b
    · subst t
      filter_upwards [hK.eventually_apply_eq_iff_implicitFunction hn hi] with v hv hk
      exact (hv.mp (hk.trans he.symm)).symm
    have ht' : K (a,t) ≠ 0 := fun hx => h (hu _ ht hx)
    filter_upwards [(hc t ht).tendsto.eventually_ne ht'] with v hv hk
    exact (hv hk).elim
  have ht : choice K =ᶠ[𝓝 a] g := by
    filter_upwards [hf,hq,hg.continuousAt.norm.tendsto.eventually_le_const (hz.symm ▸ hb)] with z hz hq hg
    exact nearestZero_eq hg hz (fun t ht => hq _ (mem_closedBall_zero_iff.mpr ht))
  exact ⟨hg.congr_of_eventuallyEq ht,(ht.and hf).mono fun z h => by rw [h.1];exact h.2⟩

end Hilbert16.Flags.nearestZero

