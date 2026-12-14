module

public import Hilbert16.Insertion.AxisSlope

@[expose] public section

/-! The secant of a function with vanishing slope on the working box. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {f : V × ℝ → ℝ}

theorem secant (ha : ∀ᶠ z in l ×ˢ 𝓝 (0:ℝ), DifferentiableAt ℝ f z)
    (hd : Tendsto (fderiv ℝ f) (l ×ˢ 𝓝 0) (𝓝 0)) :
    Tendsto (fun z => (f z - f (z.1,0)) / z.2) (l ×ˢ 𝓝 0) (𝓝 0) := by
  let K := ContinuousLinearMap.inr ℝ V ℝ
  have hj : Tendsto (fun z => ‖(fderiv ℝ f z).comp K‖) (l ×ˢ 𝓝 0) (𝓝 0) := by
    have he : Continuous (fun a : (V × ℝ) →L[ℝ] ℝ => ‖a.comp K‖) := by fun_prop
    have hh := (he.tendsto 0).comp hd
    simpa only [ContinuousLinearMap.zero_comp,norm_zero,comp_def] using hh
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨U,hU,S,hS,h⟩ := mem_prod_iff.mp (ha.and (hj.eventually (eventually_le_nhds (half_pos he))))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [prod_mem_prod hU (ball_mem_nhds 0 hr)] with z hz
  have hv (t) (ht : t ∈ ball (0:ℝ) r) :
      DifferentiableAt ℝ (fun s => f (z.1,s)) t ∧ ‖fderiv ℝ (fun s => f (z.1,s)) t‖ ≤ e/2 := by
    obtain ⟨hk,hm⟩ := h (show (z.1,t) ∈ U ×ˢ S from ⟨hz.1,hb ht⟩)
    have hi := hk.hasFDerivAt.comp t (hasFDerivAt_prodMk_right z.1 t)
    refine ⟨hi.differentiableAt,?_⟩
    exact (congrArg norm hi.fderiv).le.trans hm
  have h₀ := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_fderiv_le (fun t ht => (hv t ht).1)
    (fun t ht => (hv t ht).2) (mem_ball_self hr) hz.2
  rw [sub_zero] at h₀
  rw [dist_zero_right,norm_div]
  by_cases hu : z.2 = 0
  · rw [hu,norm_zero,div_zero]; exact he
  exact ((div_le_iff₀ (norm_pos_iff.mpr hu)).mpr h₀).trans_lt (half_lt_self he)

end Hilbert16.Insertion
