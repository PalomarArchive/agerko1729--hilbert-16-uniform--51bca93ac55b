module

public import Hilbert16.Reexpansion.External

@[expose] public section

/-! Extending the identity alternative to a fixed ordinary box. -/

noncomputable section
open Filter Function Metric Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box

def Spreads (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ t in B.slices, (F =ᶠ[𝓝 (B.atHit t.1)] 0) → F (B.slice t) = 0

variable {B : Box} {F : B.Scalar} {L : HitFloor}

theorem spreads (ha : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q) : Spreads B F := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp ha
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  have ht := ball_mem_nhds B.b hr
  filter_upwards [tendsto_fst.eventually (B.hx.eventually hU),tendsto_fst.eventually (B.hy.eventually ht),
    tendsto_snd.eventually ht] with t hx hy hz he
  let g := fun y => F (B.x t.1,y)
  have hf : AnalyticOnNhd ℝ g (ball B.b r) := by
    intro y hy
    have hs : AnalyticAt ℝ F (B.x t.1,y) := h ⟨hx,hb hy⟩
    exact hs.comp (analyticAt_const.prod analyticAt_id)
  have hu : g =ᶠ[𝓝 (B.y t.1)] (fun _ => (0:ℝ)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected hy hu hz

theorem Spreads.sub (h : Spreads B F) {σ : ℕ → ℕ} (hs : StrictMono σ) : Spreads (B.sub σ hs) F :=
  (Change.subseq B σ hs).approach.eventually h

theorem Spreads.normalize (h : Spreads B F) {n : ℕ} (W : Scales B n) (a : Flags.Exponent n) :
    Spreads B (W.normalize a F) := by
  filter_upwards [h] with t ht he
  have hz : F (B.slice t) = 0 := ht (he.mono fun q hq =>
    (div_eq_zero_iff.mp hq).resolve_right (W.pos a q).ne')
  simp [Scales.normalize,hz]

theorem Squeeze.identity (h : B.Identical F) (hs : Spreads B F) : Squeeze B F L := by
  intro k
  refine ⟨external B L,Change.same _,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hs,tendsto_fst.eventually h] with t hs he
  change 0 = F (B.slice t) / L.r t.1^k
  rw [hs he,zero_div]

variable {A : B.Axis} {m : ℕ} (C : A.Contacts F m)

theorem analytic_mass : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ C.H p := by
  have ht : Tendsto (fun p => (p,(0:ℝ))) A.rest.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [ht.eventually C.chart.large,(tendsto_id.prodMk C.base_limit).eventually C.analytic]
    with p hp ha
  have hu : AnalyticAt ℝ (fun p => (p,C.base p)) p :=
    (C.chart.analytic _ hp).comp (f := fun p => (p,(0:ℝ))) (analyticAt_id.prod analyticAt_const)
  exact Finset.analyticAt_fun_sum (Finset.range (m-1)) fun j _ =>
    ((analytic_vertical ha j).comp (f := fun p => (p,C.base p)) hu).pow (Elimination.power m j)

end Hilbert16.Reexpansion.External
