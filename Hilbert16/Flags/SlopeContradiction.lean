module

public import Hilbert16.Flags.JetRing

@[expose] public section

/-! A diverging derivative on a short horizontal segment
contradicts a uniform finite limit. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion
variable {X : Type*} {l : Filter X} [l.NeBot] {f g : X → ℝ → ℝ} {r : X → ℝ} {a : ℝ}

lemma slope_contradiction
    (hf : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),AnalyticAt ℝ (f w.1) w.2)
    (hg : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),AnalyticAt ℝ (g w.1) w.2)
    (he : ∀ᶠ w in l,deriv (f w) =ᶠ[𝓝 0] g w)
    (ht : Tendsto (uncurry f) (l ×ˢ 𝓝 0) (𝓝 a))
    (hr : Tendsto r l atTop)
    (hl : ∀ᶠ w in l ×ˢ 𝓝 (0:ℝ),r w.1 ≤ |g w.1 w.2|) : False := by
  have hz := ht.eventually (ball_mem_nhds a (by norm_num : (0:ℝ)<1/2))
  obtain ⟨U,hU,J,hJ,hc⟩ := mem_prod_iff.mp (hf.and (hg.and (hl.and hz)))
  obtain ⟨R,hR,hK⟩ := Metric.mem_nhds_iff.mp hJ
  have hd := (tendsto_inv_atTop_zero.comp hr).eventually (ball_mem_nhds (0:ℝ) hR)
  obtain ⟨x,hx,he,hr,hd⟩ := (Filter.Eventually.and hU (he.and ((hr.eventually_gt_atTop 0).and hd))).exists
  let b := (r x)⁻¹
  have hp : 0 < b := inv_pos.mpr hr
  have hI : Icc 0 b ⊆ J := by
    intro t ht
    refine hK ?_
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    change b ∈ ball 0 R at hd
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp] at hd
    exact ht.2.trans_lt hd
  have h (t) (ht : t ∈ Icc 0 b) := hc (show (x,t) ∈ U ×ˢ J from ⟨hx,hI ht⟩)
  have ha : AnalyticOnNhd ℝ (f x) (Icc 0 b) := fun t ht => (h t ht).1
  have hg : AnalyticOnNhd ℝ (g x) (Icc 0 b) := fun t ht => (h t ht).2.1
  have hd : AnalyticOnNhd ℝ (deriv (f x)) (Icc 0 b) := fun t ht =>
    ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).analyticAt _).comp (ha _ ht).fderiv
  have h₀ : 0 ∈ Icc (0:ℝ) b := ⟨le_rfl,hp.le⟩
  have hb : b ∈ Icc (0:ℝ) b := ⟨hp.le,le_rfl⟩
  have heq := hd.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Icc h₀ he
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope (f x) hp ha.continuousOn
    (ha.differentiableOn.mono Ioo_subset_Icc_self)
  have ht := Ioo_subset_Icc_self ht
  have hv : r x ≤ |g x t| := (h t ht).2.2.1
  rw [← heq ht,hs,sub_zero,abs_div,abs_of_pos hp,le_div_iff₀ hp,show r x * b = 1 from mul_inv_cancel₀ hr.ne'] at hv
  have h₁ : dist (f x 0) a < 1/2 := (h 0 h₀).2.2.2
  have h₂ : dist (f x b) a < 1/2 := (h b hb).2.2.2
  rw [← Real.dist_eq] at hv
  linarith [dist_triangle_right (f x b) (f x 0) a]

end Hilbert16.Insertion

