module

public import Hilbert16.Flags.ForcedSigned

@[expose] public section

/-! Reading the exact complex transverse derivatives
as real derivatives on a linked state graph. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

def inputsCLM : B.X × B.Y →L[ℝ] Point D.n (ComplexSpace B.Y) :=
  (ContinuousLinearMap.pi (fun i => if h : D.M.dep i then 0 else Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (D.index h)).comp (G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y))))).prod
  ((incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y))

lemma inputsCLM_free {i : Fin (D.n+1)} (hi : ¬D.M.dep i) (w : B.X × B.Y) :
    (G.inputsCLM w).1 i = (G.pointAt (incline B.Y) Prod.snd w).1 i := by
  simp only [inputsCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.pi_apply,dite_eq_right hi,ContinuousLinearMap.comp_apply,
    pointAt,System.sensed,System.W,observe,comp_apply,Fin.rev_rev,D.free_node hi]
  rfl

lemma inputsCLM_ord (v : B.Y) : G.inputsCLM (0,v) = (0,incline B.Y v) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : D.M.dep i <;> simp [inputsCLM,hi]

abbrev testAt := G.pointAt (incline B.Y) Prod.snd

variable {G} (h : G.Linked bg)
include h

lemma Linked.test_rebuild : D.M.rebuild bg ∘ G.inputsCLM =ᶠ[B.nearby] G.testAt := by
  filter_upwards [h.probe.interior.eventually (D.M.interior_balanced _ _)] with x hx
  refine (D.M.rebuild_balanced _ _).unique hx rfl (fun i hi => ?_)
  exact (D.M.regenerated_free bg hi _).trans (G.inputsCLM_free hi x)

variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
  (hs : D.M.TestSigned bg (incline B.Y B.b) F) (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f)
include hs he

lemma Linked.signed_member : f ∈ (G.presented bg).ring := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  exact ⟨U,J,hj,hU,(hu.comp_tendsto h.probe.interior).trans he⟩

lemma Linked.signed_analytic : ∀ᶠ w in B.nearby,AnalyticAt ℝ f w := by
  have hv := h.probe.interior.eventually hs.analytic
  apply eventually_bind.mpr
  filter_upwards [hv.filter_mono B.ranges_le_nearby,G.point_analytic.filter_mono B.ranges_le_nearby,
    eventually_bind.mp he] with w hv hw he
  have ho := (Complex.reCLM.analyticAt _).comp ((hv.restrictScalars (𝕜 := ℝ)).comp hw)
  exact (ho.congr (he.mono fun _ h => congrArg Complex.re h)).eventually_analyticAt

theorem Linked.signed_derivative (v : B.X × B.Y) :
    D.M.forced bg (G.inputsCLM v) F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ Scales.diff f v := by
  have ha : ∀ᶠ w in B.nearby,∀ i,D.M.dep i → AnalyticAt ℂ (bg i) (G.inputsCLM w).2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : D.M.dep i
    · exact (((D.M.interiorFilter_snd _ _).comp h.probe.interior).eventually (h.analytic i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  have hp := (h.test_rebuild.fun_comp F).trans he
  have hd : fderiv ℝ ((F ∘ D.M.rebuild bg) ∘ G.inputsCLM) =ᶠ[B.nearby] fderiv ℝ (Complex.ofReal ∘ f) :=
    eventually_bind.mpr ((eventually_bind.mp hp).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜 := ℝ) he)
  filter_upwards [ha,hd,h.test_rebuild,h.probe.interior.eventually hs.analytic,h.signed_analytic hs he] with w ha hd ht hu hv
  change D.M.rebuild bg (G.inputsCLM w) = G.testAt w at ht
  change AnalyticAt ℂ F (G.testAt w) at hu
  rw [← ht] at hu
  have hh := (hu.comp (D.M.rebuild_analytic bg ha)).differentiableAt.hasFDerivAt
  have hk := ((hh.restrictScalars ℝ).comp w G.inputsCLM.hasFDerivAt).fderiv
  have hr := (Complex.ofRealCLM.hasFDerivAt.comp w hv.differentiableAt.hasFDerivAt).fderiv
  have he := DFunLike.congr_fun (hk.symm.trans (hd.trans hr)) v
  change fderiv ℂ (F ∘ D.M.rebuild bg) (G.inputsCLM w) (G.inputsCLM v) = _ at he
  rw [D.M.forced_eq bg _ ha hu.differentiableAt,ht] at he
  exact he

end Hilbert16.Insertion.StateGraph

