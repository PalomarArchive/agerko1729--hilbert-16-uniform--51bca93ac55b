module

public import Hilbert16.Flags.GraphSubstitution

@[expose] public section

/-! Directional derivatives on an implicit center. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Scales
variable {B : Box} {K : B.Scalar} {p : B.X × B.Y}

lemma Scales.jet_one_eq_diff (hk : DifferentiableAt ℝ K p) (v : B.Y) :
    Scales.jet K 1 v p = diff K (0,v) p := by
  have h : HasDerivAt (fun t : ℝ => (p.1,p.2 + t • v)) (0,v) 0 := by
    have he : (fun t : ℝ => (p.1,p.2 + t • v)) = fun t => p + t • (0,v) := by ext <;> simp
    rw [he]
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add p)
  unfold Scales.jet axial
  rw [iteratedDeriv_one]
  exact (hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv

namespace Box.Axis
variable {A : B.Axis} {u : A.rest.Scalar} {n : ℕ} {W : Scales B n} {V : Scales A.rest n}
  (h : A.RootGraph K u)

lemma diff_plan {p : A.rest.X × A.rest.Y} {F : B.Scalar} (hu : DifferentiableAt ℝ u p)
    (hf : DifferentiableAt ℝ F (A.plan u p)) (v : A.rest.X × A.rest.Y) :
    diff (F ∘ A.plan u) v p = diff F (A.flat v) (A.plan u p) + diff u v p * diff F (0,A.dir) (A.plan u p) := by
  have ha : DifferentiableAt ℝ (A.plan u) p := (A.analytic _).differentiableAt.comp p (differentiableAt_id.prodMk hu)
  unfold diff
  rw [fderiv_comp p hf ha,ContinuousLinearMap.comp_apply,A.plan_diff hu,map_add,map_smul]
  rfl

namespace RootGraph
include h

lemma near_analytic : ∀ᶠ p in A.rest.nearby, AnalyticAt ℝ u p :=
  eventually_bind.mpr (h.analytic.mono fun _ h => h.eventually_analyticAt)

lemma derivative_limit (hk : ∀ᶠ z in B.ranges, AnalyticAt ℝ K z) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (diff K (0,A.dir)) B.nearby (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := h.simple
  refine ⟨c,hc,Box.tendsto_nearby (ht.congr' ?_) (hk.mono fun _ h => (analytic_diff h _).continuousAt)⟩
  exact hk.mono fun _ h => jet_one_eq_diff h.differentiableAt _

lemma derivative (hk : ∀ᶠ z in B.ranges, AnalyticAt ℝ K z) (v : A.rest.X × A.rest.Y) :
    diff u v =ᶠ[A.rest.nearby] ((-diff K (A.flat v) * (diff K (0,A.dir))⁻¹) ∘ A.plan u) := by
  obtain ⟨c,hc,ht⟩ := h.derivative_limit hk
  have hf : ∀ᶠ p in A.rest.nearby, fderiv ℝ (K ∘ A.plan u) p = 0 := by
    refine eventually_bind.mpr ((eventually_bind.mp h.zero).mono fun w he => ?_)
    change K ∘ A.plan u =ᶠ[𝓝 w] 0 at he
    change fderiv ℝ (K ∘ A.plan u) =ᶠ[𝓝 w] 0
    simpa using he.fderiv (𝕜 := ℝ)
  have ha := eventually_bind.mpr (hk.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [h.near_analytic,h.nearby.eventually ha,hf,(ht.comp h.nearby).eventually_ne hc] with p hu hk hf hn
  have hh := diff_plan hu.differentiableAt hk.differentiableAt v
  rw [show diff (K ∘ A.plan u) v p = 0 from DFunLike.congr_fun hf v] at hh
  change diff u v p = -(diff K (A.flat v) (A.plan u p)) * (diff K (0,A.dir) (A.plan u p))⁻¹
  change diff K (0,A.dir) (A.plan u p) ≠ 0 at hn
  rw [← div_eq_mul_inv,eq_div_iff hn]
  linarith

theorem differential (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) : V.Differential := by
  have hK := hk.derivatives hw
  have hv := h.analytic_scales ha hw.analytic
  have hp := h.pull ha hw hk
  have ht := hK.analytic.filter_mono B.ranges_le_nearby
  obtain ⟨c,hc,hr⟩ := h.derivative_limit ht
  have hi : W.Regular (diff K (0,A.dir))⁻¹ := by
    apply (hK.regular _).inv hw.analytic (a := 0)
    rw [normalize_zero]
    exact ⟨c,hc,(hr.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b)⟩
  have hu (v) : V.Regular (diff u v) :=
    (hp.regular hw.analytic hv ((hK.regular (A.flat v)).neg.mul hi)).congr (h.derivative ht v).symm
  intro i
  let F := W.Z i
  have hF := hw i
  have hb := h.nearby.eventually hF.analytic
  refine Derivatives.congr ?_ (ha i)
  refine ⟨?_,fun v => ?_⟩
  · filter_upwards [h.near_analytic,hb] with x hu hf
    exact hf.comp ((A.analytic _).comp (analyticAt_id.prod hu))
  have hh (w) := hp.regular hw.analytic hv (hF.regular w)
  refine ((hh (A.flat v)).add ((hu v).mul (hh (0,A.dir)))).congr ?_
  filter_upwards [h.near_analytic,hb] with x hu hf
  exact (diff_plan hu.differentiableAt hf.differentiableAt v).symm

end RootGraph
end Box.Axis
end Hilbert16.Elimination



