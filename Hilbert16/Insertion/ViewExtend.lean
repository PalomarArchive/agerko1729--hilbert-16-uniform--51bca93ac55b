module

public import Hilbert16.Insertion.ViewStart

@[expose] public section

/-! Transferring the recorded equations and velocities through
a projection after appending independent coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) {σ : ℕ → ℕ} {q : Y.points →L[ℝ] X.points}
  (hr : ReadsDivisors X.chart Y.chart q σ) {W : Workspace B Y.system}
  (h : v.W.Prefix W) {p : Y.points → W.Inputs}
  (hp : h.drop ∘ p =ᶠ[Y.box.nearby] v.p ∘ q)
include hr h hp

theorem carry {f} (hf : Cleared (D := X.chart) (v.W.ring S) L v.p f) :
    Cleared (D := Y.chart) (W.ring S) (L.pull hr.inc.tendsto_atTop) p (f ∘ q) := by
  obtain ⟨a,ha,b,hb,hd,he⟩ := hf
  refine ⟨_,h.raw S ha,_,h.raw S hb,?_,?_⟩
  · exact (hr.pull hd (L.pull hr.inc.tendsto_atTop).visible_r).congr (hp.symm.fun_comp b)
  exact EventuallyEq.trans (hr.nearby.eventually he) (hp.symm.fun_comp (a/b))

omit hr
theorem next_address : W.original ∘ p =ᶠ[Y.box.nearby] v.address ∘ q :=
  hp.mono fun _ he => (h.original _).symm.trans (congrArg v.W.original he)

include hr
theorem carry_trace (g : Y.points × v.W.Inputs →L[ℝ] W.Inputs) (he : p = fun z => g (z,v.p (q z))) :
    Cleared.ChartTrace (W.ring S) Y.chart (L.pull hr.inc.tendsto_atTop) p := by
  have ht := hr.nearby.eventually v.trace.analytic
  refine ⟨?_,fun a u => ?_⟩
  · rw [he]
    exact ht.mono fun z hz => (g.analyticAt _).comp (analyticAt_id.prod (hz.comp (q.analyticAt _)))
  let t := a.comp g
  let b := t.comp (ContinuousLinearMap.inr ℝ Y.points v.W.Inputs)
  have hx := v.carry hr h hp (v.trace.coordinates b (q u))
  have hc : Cleared (D := Y.chart) (W.ring S) (L.pull hr.inc.tendsto_atTop) p (fun _ => t (u,0)) :=
    Cleared.from_base (R := W.ring S) (D := Y.chart) (L := L.pull hr.inc.tendsto_atTop) (p := p) (RawTerm.const (t (u,0)))
  refine (hc.add hx).congr ?_
  filter_upwards [ht] with z hz
  have hd := g.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hz.differentiableAt.hasFDerivAt.comp z q.hasFDerivAt))
  have hu : fderiv ℝ p z u = g (u,fderiv ℝ v.p (q z) (q u)) := by
    rw [he]
    exact congrArg (fun d : Y.points →L[ℝ] W.Inputs => d u) hd.fderiv
  change t (u,0) + t (0,fderiv ℝ v.p (q z) (q u)) = a (fderiv ℝ p z u)
  rw [hu,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

end View
end Hilbert16.Insertion
