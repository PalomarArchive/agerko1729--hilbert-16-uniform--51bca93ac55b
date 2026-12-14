module

public import Hilbert16.Transfer.Sector.Recovery

@[expose] public section

/-! Continuous passage to the limit under the small-root formula. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {α : Type*} {l : Filter α} {F : α → ℂ → ℂ} {u : α → ℂ} {f : ℂ → ℂ} {a : ℂ}

lemma integral_limit (hc : ∀ z∈rim,ContinuousAt f z) (hh : ∀ᶠ i in l,ContinuousOn (F i) rim)
    (ht : ∀ z∈rim,Tendsto (fun p : α × ℂ => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f z))) :
    Tendsto (fun i => integral (F i)) l (𝓝 (integral f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : ∀ᶠ p : α × ℂ in l ×ˢ 𝓝ˢ rim, ‖F p.1 p.2-f p.2‖ ≤ ε := by
    refine (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall (fun z hz => ?_)
    have hv := ((ht z hz).sub ((hc z hz).tendsto.comp tendsto_snd)).norm
    rw [sub_self,norm_zero] at hv
    exact hv.eventually_le_const hε
  have he := eventually_prod_principal_iff.mp (hu.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
  filter_upwards [he,hh] with i he hh
  rw [dist_eq_norm,← sub hh (fun z hz => (hc z hz).continuousWithinAt)]
  exact (bound he).trans_lt (by linarith)

theorem Near.limit (h : Near f) (ha : ‖a‖≤1/6) (hv : ∀ᶠ i in l,Near (F i) ∧ ‖u i‖ ≤ 1/6)
    (hu : Tendsto u l (𝓝 a)) (hf : ∀ z∈rim,Tendsto (fun p : α × ℂ => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f z))) :
    Tendsto (fun i => solve (F i) (u i)) l (𝓝 (solve f a)) := by
  have hh z (hz : z∈rim) : (f z-a)/z ∈ Complex.slitPlane := .inl (right ((h.near ha hz).trans_lt (by norm_num)))
  refine integral_limit (fun z hz => ?_) (hv.mono (fun _ hi => hi.1.cont hi.2)) (fun z hz => ?_)
  · exact ((((h.hol z (rim_size hz)).sub analyticAt_const).div analyticAt_id (rim_ne hz)).clog (hh z hz)).continuousAt
  have he := ((hf z hz).sub (hu.comp tendsto_fst)).div tendsto_snd (rim_ne hz)
  exact ((Complex.hasDerivAt_log (hh z hz)).continuousAt).tendsto.comp he

end Hilbert16.Transfer.Sector.LogCircle

