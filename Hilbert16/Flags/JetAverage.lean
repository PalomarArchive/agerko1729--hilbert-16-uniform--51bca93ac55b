module

public import Hilbert16.Flags.JetBundle

@[expose] public section

/-! Averaging a compact family by a continuous linear map
costs its operator norm, at every derivative order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
open scoped Classical

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}

set_option synthInstance.maxSize 512
private local instance : NormedAddCommGroup C(S,E × F →L[ℝ] G) := inferInstance
private local instance : NormedSpace ℝ C(S,E × F →L[ℝ] G) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] C(S,G)) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] C(S,G)) := inferInstance

set_option maxHeartbeats 1000000 in
theorem bound_bundle_order (k : ℕ) (hf : ∀ t ∈ S,ContDiffAt ℝ k f (a,t))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (bundle S f) a‖ ≤ B := by
  induction k generalizing G with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact (ContinuousMap.norm_le _ hB).mpr fun t => by rw [apply S (fun t ht => (hf t ht).continuousAt)]; exact h _ t.2
  | succ k ih =>
    rw [Nat.cast_succ] at hf
    have hd : ∀ t ∈ S,ContDiffAt ℝ k (fderiv ℝ f) (a,t) := fun t ht => (hf t ht).fderiv_right le_rfl
    have he : fderiv ℝ (bundle S f) =ᶠ[𝓝 a] swapDiff S ∘ bundle S (fderiv ℝ f) := by
      filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) fun t ht =>
        ((hf t ht).of_le (le_add_of_nonneg_left (by positivity))).eventually (by simp)] with x hx
      exact (derivative S hx).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ k).eq_of_nhds,
      (swapDiff S).iteratedFDeriv_comp_left (smooth_bundle_order S k hd) le_rfl]
    refine ((swapDiff (E := E) (G := G) S).norm_compContinuousMultilinearMap_le
      (iteratedFDeriv ℝ k (bundle S (fderiv ℝ f)) a)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_swapDiff (E := E) (G := G) S)).trans
      (ih hd (by simpa only [norm_iteratedFDeriv_fderiv] using h))

variable {S} (M : C(S,ℂ) →L[ℂ] ℂ) {f g : E × F → ℂ} {k : ℕ} {B : ℝ}

theorem smooth_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) :
    ContDiffAt ℝ k (fun w => mean M (fun t => f (w,t))) a :=
  (M.restrictScalars ℝ).contDiff.contDiffAt.comp a (smooth_bundle_order S k hf)

theorem bound_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun w => mean M (fun t => f (w,t))) a‖ ≤ ‖M‖ * B := by
  change ‖iteratedFDeriv ℝ k ((M.restrictScalars ℝ) ∘ bundle S f) a‖ ≤ _
  rw [(M.restrictScalars ℝ).iteratedFDeriv_comp_left (smooth_bundle_order S k hf) le_rfl]
  exact ((M.restrictScalars ℝ).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (bound_bundle_order S k hf hB h) (norm_nonneg M))

theorem difference_mean_order (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) (hg : ∀ t ∈ S, ContDiffAt ℝ k g (a,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k (f-g) (a,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun w => mean M (fun t => f (w,t)) - mean M (fun t => g (w,t))) a‖ ≤ ‖M‖ * B := by
  have he : (fun w => mean M (fun t => f (w,t)) - mean M (fun t => g (w,t))) =ᶠ[𝓝 a]
      (fun w => mean M (fun t => (f-g) (w,t))) := by
    filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ k f (x,t)) (fun t ht => (hf t ht).eventually (by simp)),
      uniform S (P := fun x t => ContDiffAt ℝ k g (x,t)) (fun t ht => (hg t ht).eventually (by simp))] with w hf hg
    change M (bundle S f w) - M (bundle S g w) = M (bundle S (f-g) w)
    rw [← map_sub]
    refine congrArg M (ContinuousMap.ext fun t => ?_)
    change bundle S f w t - bundle S g w t = _
    rw [apply S (fun t ht => (hf t ht).continuousAt),apply S (fun t ht => (hg t ht).continuousAt),
      apply S (f := f-g) (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt)]
    rfl
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact bound_mean_order M (fun t ht => (hf t ht).sub (hg t ht)) hB h


end Hilbert16.Transfer.CompactJet
