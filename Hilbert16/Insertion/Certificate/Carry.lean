module

public import Hilbert16.Insertion.Certificate.View
public import Hilbert16.Insertion.ViewExtend

@[expose] public section

/-! # Carrying certified denominators to an enlarged workspace -/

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
  (w : K.WidthRules) (hk : ∀ f ∈ K.algebra X.chart,f ∘ q ∈ K.algebra Y.chart)
include hr h hp w hk

theorem certified_carry {f} (hf : Insertion.Certified (D := X.chart) K (v.W.ring S) L v.p f) :
    Insertion.Certified (D := Y.chart) K (W.ring S) (L.pull hr.inc.tendsto_atTop) p (f ∘ q) := by
  obtain ⟨a,ha,b,hb,hd,hW,he⟩ := hf
  refine ⟨_,h.raw S ha,_,h.raw S hb,?_,w.germ (hk _ hW) (hp.symm.fun_comp b),?_⟩
  · exact (hr.pull hd (L.pull hr.inc.tendsto_atTop).visible_r).congr (hp.symm.fun_comp b)
  exact EventuallyEq.trans (hr.nearby.eventually he) (hp.symm.fun_comp (a/b))

theorem certified_carry_trace (hv : v.Certified) (g : Y.points × v.W.Inputs →L[ℝ] W.Inputs) (he : p = fun z => g (z,v.p (q z))) :
    Insertion.Certified.Trace K (W.ring S) Y.chart (L.pull hr.inc.tendsto_atTop) p := by
  have ht := hr.nearby.eventually v.trace.analytic
  refine ⟨?_,fun a u => ?_⟩
  · rw [he]
    exact ht.mono fun z hz => (g.analyticAt _).comp (analyticAt_id.prod (hz.comp (q.analyticAt _)))
  let t := a.comp g
  let b := t.comp (ContinuousLinearMap.inr ℝ Y.points v.W.Inputs)
  have hx := v.certified_carry hr h hp w hk (hv.trace.coordinates b (q u))
  have hc : Insertion.Certified (D := Y.chart) K (W.ring S) (L.pull hr.inc.tendsto_atTop) p (fun _ => t (u,0)) :=
    Insertion.Certified.from_base (K := K) (R := W.ring S) (D := Y.chart) (L := L.pull hr.inc.tendsto_atTop) (p := p) (RawTerm.const (t (u,0)))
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
