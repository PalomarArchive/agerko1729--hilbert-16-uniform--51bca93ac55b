module

public import Hilbert16.Flags.Holomorphic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# Regularity of the contour and side functions

The implicit function agrees with the first crossing by uniqueness
on the vertical segment. No prior continuity of the selected root
is needed.
-/

open Filter Set Function Complex
open scoped Topology ContDiff

noncomputable section

namespace Hilbert16.Flags

theorem smooth_root {m : ℕ∞ω} (hm : m ≠ 0) {F : ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {u : ℝ}
    (hw : ContinuousAt w u) (hv : v u ∈ Ioo 0 (w u)) (hz : F (u,v u) = 0)
    (hu : ∀ᶠ x in 𝓝 u, ∀ t ∈ Ioo 0 (w x), F (x,t) = 0 → t = v x)
    (hf : ContDiffAt ℝ m F (u,v u)) (hs : deriv (fun t => F (u,t)) (v u) ≠ 0) :
    ContDiffAt ℝ m v u := by
  have hi : ((fderiv ℝ F (u,v u)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    have hd := ((hf.differentiableAt hm).hasFDerivAt.comp (v u) (hasFDerivAt_prodMk_right u (v u)))
    rw [← hd.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hs), by
      ext
      change (1:ℝ) * deriv (fun t => F (u,t)) (v u) = _
      rw [one_mul]
      rfl⟩
  let f := hf.implicitFunction hm hi
  have he : f u = v u := hf.implicitFunction_apply_self hm hi
  have hreg : ContDiffAt ℝ m f u := hf.contDiffAt_implicitFunction hm hi
  have hc := hreg.continuousAt
  have heq : f =ᶠ[𝓝 u] v := by
    filter_upwards [hu, hf.eventually_apply_implicitFunction hm hi,
      hc.eventually (lt_mem_nhds (he.symm ▸ hv.1)), hc.eventually_lt hw (he.symm ▸ hv.2)]
      with x hu hx hl hh
    exact hu (f x) ⟨hl,hh⟩ (hx.trans hz)
  exact hreg.congr_of_eventuallyEq heq.symm

theorem analytic_point (p : ℝ × ℝ) : AnalyticAt ℝ (fun p => point p.1 p.2) p := by
  exact ((ofRealCLM.analyticAt _).comp analyticAt_fst).add
    (((ofRealCLM.analyticAt _).comp analyticAt_snd).mul analyticAt_const)

theorem analytic_re {f : ℂ → ℂ} {p : ℝ × ℝ} (h : AnalyticAt ℂ f (point p.1 p.2)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => (f (point p.1 p.2)).re) p :=
  (reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (x := p) (analytic_point p))

theorem analytic_im {f : ℂ → ℂ} {p : ℝ × ℝ} (h : AnalyticAt ℂ f (point p.1 p.2)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => (f (point p.1 p.2)).im) p :=
  (imCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (x := p) (analytic_point p))

theorem analytic_re_real {f : ℂ → ℂ} {u : ℝ} (h : AnalyticAt ℂ f u) :
    AnalyticAt ℝ (fun t : ℝ => (f t).re) u :=
  (reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt u))

variable {θ S : ℝ → ℝ → ℝ} {d y : ℝ → ℝ} {u C ε : ℝ}

theorem smooth_crossing {m : ℕ∞ω} (hm : m ≠ 0) (hd : ContinuousAt d u)
    (ht : ∀ᶠ x in 𝓝 u, Turning (θ x) C (d x)) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (hf : ContDiffAt ℝ m (uncurry θ) (u,crossing (θ u) (y u))) (he : ContDiffAt ℝ m y u) :
    ContDiffAt ℝ m (fun x => crossing (θ x) (y x)) u := by
  have ht' := ht.self_of_nhds
  have hy' := hy.self_of_nhds
  have hh := ht'.hit hy'
  refine smooth_root (F := fun p => θ p.1 p.2 - y p.1) (w := fun x => min C 2/d x)
    hm (continuousAt_const.div hd ht'.rate.ne') hh.1 (sub_eq_zero.mpr hh.2) ?_
    (hf.sub (he.comp _ contDiffAt_fst)) ?_
  · filter_upwards [ht,hy] with x ht hy t ht' he
    exact ht.mono.injOn ⟨ht'.1.le,ht'.2.le.trans ht.end_le⟩ (ht.hit_mem hy)
      ((sub_eq_zero.mp he).trans (ht.hit hy).2.symm)
  change deriv (fun t => θ u t - y u) _ ≠ 0
  rw [deriv_sub_const]
  exact ((half_pos ht'.rate).trans_le (ht'.slope _ (ht'.hit_mem hy'))).ne'

theorem smooth_side {m : ℕ∞ω} (hm : m ≠ 0) (hd : ContinuousAt d u)
    (hs : ∀ᶠ x in 𝓝 u, SideSegment (θ x) (S x) C (d x) ε)
    (hf : ContDiffAt ℝ m (uncurry S) (u,sideHeight (S u))) :
    ContDiffAt ℝ m (fun x => sideHeight (S x)) u := by
  have h := hs.self_of_nhds
  have hh := h.graph
  have hl := h.interval.1.trans hh.1.1
  have hu := hh.1.2.trans h.interval.2.2
  have ht : sideHeight (S u) ∈ Icc 0 (C/d u) := ⟨hl.le,hu.le.trans h.turn.end_le⟩
  refine smooth_root (F := uncurry S) (w := fun x => min C 2/d x) hm
    (continuousAt_const.div hd h.turn.rate.ne') ⟨hl,hu⟩ hh.2 ?_ hf ?_
  · filter_upwards [hs] with x h t ht he
    obtain ⟨h₁,h₂⟩ := h.sign (Ioo_subset_Icc_self ht)
    change S x t = 0 at he
    exact le_antisymm (le_of_not_gt fun e => (h₂.mpr e).ne he)
      (le_of_not_gt fun e => (h₁.mpr e).ne' he)
  have hy := goodAngle_mem h.epsilon h.large
  have he := h.turn.mono (h.turn.hit_mem hy) ht hh.1.1
  rw [(h.turn.hit hy).2] at he
  have hr := (h.turn.compare rightAngle_mem ht).2.mpr hh.1.2
  exact (h.slope _ ht ((goodAngle_bounds h.epsilon h.large).1.trans he.le)
    (hr.le.trans (by linarith [Real.pi_pos]))).ne

end Hilbert16.Flags
