module

public import Hilbert16.Separation

@[expose] public section

/-!
# Local analytic factorization through a regular projection

Only levels in the specified subset of the target have to
annihilate the differential on the kernel.
-/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : X → Y} {x : X}

theorem levels (h : AnalyticAt ℝ A x) (hi : Surjective (fderiv ℝ A x)) :
    ∃ R : Y × X → X, AnalyticAt ℝ R (A x,x) ∧ R (A x,x) = x ∧
      (∀ᶠ z in 𝓝 (A x,x), A (R z) = z.1) ∧ (∀ᶠ y in 𝓝 x, R (A y,y) = y) :=
  regular_levels h hi

theorem right_inverse (h : AnalyticAt ℝ A x) (hi : Surjective (fderiv ℝ A x)) :
    ∃ R : Y → X, AnalyticAt ℝ R (A x) ∧ R (A x) = x ∧ ∀ᶠ y in 𝓝 (A x), A (R y) = y := by
  obtain ⟨R,hR,hx,hr,_⟩ := levels h hi
  have he : AnalyticAt ℝ (fun y => (y,x)) (A x) := analyticAt_id.prod analyticAt_const
  exact ⟨_,hR.comp_of_eq he rfl,hx,he.continuousAt.eventually hr⟩

theorem local_factor {s : Set Y} {u : X → E} (h : AnalyticAt ℝ A x)
    (hi : Surjective (fderiv ℝ A x)) (hu : AnalyticAt ℝ u x)
    (hf : ∀ᶠ y in 𝓝 x, A y ∈ s → ∀ v, fderiv ℝ A y v = 0 → fderiv ℝ u y v = 0) :
    ∃ f : Y → E, AnalyticAt ℝ f (A x) ∧ ∀ᶠ y in 𝓝 x, A y ∈ s → u y = f (A y) := by
  obtain ⟨R,hR,hx,hr,he⟩ := levels h hi
  have ht : Tendsto R (𝓝 (A x,x)) (𝓝 x) := by
    simpa only [hx] using hR.continuousAt.tendsto
  obtain ⟨T,hT,U,hU,hm⟩ := mem_nhds_prod_iff.mp (hr.and (hR.eventually_analyticAt.and
    (ht.eventually (h.eventually_analyticAt.and (hu.eventually_analyticAt.and hf)))))
  obtain ⟨r,hp,hb⟩ := Metric.mem_nhds_iff.mp hU
  let B := Metric.ball x r
  have hconst (t : Y) (ht : t ∈ T) (hs : t ∈ s) (y : X) (hy : y ∈ B) :
      u (R (t,y)) = u (R (t,x)) := by
    let g := fun w => R (t,w)
    let f := u ∘ g
    have hd (w : X) (hw : w ∈ B) : HasFDerivAt f (0 : X →L[ℝ] E) w := by
      obtain ⟨ha,hg,hA,hu,hf⟩ := hm (show (t,w) ∈ T ×ˢ U from ⟨ht,hb hw⟩)
      have hg' : AnalyticAt ℝ g w := hg.comp (analyticAt_const.prod analyticAt_id)
      have h₀ : A ∘ g =ᶠ[𝓝 w] fun _ => t :=
        (Metric.isOpen_ball.eventually_mem hw).mono fun v hv => (hm (show (t,v) ∈ T ×ˢ U from ⟨ht,hb hv⟩)).1
      have hv := hg'.differentiableAt.hasFDerivAt
      have he := (hA.differentiableAt.hasFDerivAt.comp w hv).unique
        ((hasFDerivAt_const t w).congr_of_eventuallyEq h₀)
      refine (hu.differentiableAt.hasFDerivAt.comp w hv).congr_fderiv ?_
      ext v
      exact hf (ha.symm ▸ hs) _ (DFunLike.congr_fun he v)
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero (f := f)
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn _ hw))
      hy (Metric.mem_ball_self hp)
  let f := fun t => u (R (t,x))
  have hg : AnalyticAt ℝ (fun t => (t,x)) (A x) := analyticAt_id.prod analyticAt_const
  refine ⟨f,(hu.comp_of_eq hR hx).comp_of_eq hg rfl,?_⟩
  filter_upwards [he,h.continuousAt hT,Metric.ball_mem_nhds _ hp] with y hy ht hb hs
  exact (congrArg u hy).symm.trans (hconst _ ht hs _ hb)

end Hilbert16.GlobalGraph
