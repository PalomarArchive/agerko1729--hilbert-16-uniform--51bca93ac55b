module

public import Hilbert16.Interior.ProbePath
public import Hilbert16.Separation

@[expose] public section

/-! # Analytic test of a germ on a regular solution fibre -/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem on_rays {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x)
    (h : ∀ u, (fun t : ℝ => f (x + t • u)) =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds _ hr] with y hy
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (x + t • (y-x))) (Icc 0 1) := by
    intro t ht
    have hin : x + t • (y-x) ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [dist_eq_norm] using hy)
    exact (he hin).comp (f := fun t : ℝ => x + t • (y-x))
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0:ℝ)) (fun _ _ => analyticAt_const)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) (h (y-x)) (right_mem_Icc.mpr zero_le_one)
  simpa using hh

theorem fiber_paths {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {F : X → Y} {f : X → ℝ} {x : X}
    (hF : AnalyticAt ℝ F x) (hi : Surjective (fderiv ℝ F x)) (hf : AnalyticAt ℝ f x)
    (h : ∀ γ : ℝ → X, AnalyticAt ℝ γ 0 → γ 0 = x → (∀ᶠ t in 𝓝 0, F (γ t) = F x) →
      f ∘ γ =ᶠ[𝓝 0] 0) : ∀ᶠ z in 𝓝 x, F z = F x → f z = 0 := by
  obtain ⟨R,hR,hx,he⟩ := regular_retraction hF hi
  have hz : f ∘ R =ᶠ[𝓝 x] 0 := by
    apply on_rays (hf.comp_of_eq hR hx)
    intro u
    let g := fun t : ℝ => x + t • u
    have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h0 : g 0 = x := by simp [g]
    apply h (R ∘ g) (hR.comp_of_eq hg h0) (by simp [h0,hx])
    exact ((show Tendsto g (𝓝 0) (𝓝 x) from h0 ▸ hg.continuousAt.tendsto).eventually he).mono
      fun _ hh => hh.1
  filter_upwards [hz,he] with z hz he hF
  simpa [he.2 hF] using hz

variable {ι : Type} {v : ι → X → X} {f : X → ℝ} {x : X}

theorem first_nonzero [DecidableEq ι] (hf : f x = 0) {w : List ι} (hw : test v f w x ≠ 0) :
    ∃ j ∈ w.tails.toFinset, test v f j x = 0 ∧ ∃ i, fderiv ℝ (test v f j) x (v i x) ≠ 0 := by
  induction w with
  | nil => exact (hw hf).elim
  | cons i w ih =>
    by_cases he : test v f w x = 0
    · exact ⟨w,by simp,he,i,hw⟩
    obtain ⟨j,hj,he,hv⟩ := ih he
    exact ⟨j,by simpa using Finset.mem_insert_of_mem (b := i::w) hj,he,hv⟩

end Hilbert16.Probe
