module

public import Hilbert16.Flags.TrackSlide

@[expose] public section

/-! Freezing an ordinary analytic section of a linked background.
Only logarithmic chains issuing from backgrounds that vary in the
distinguished coordinate need to be controlled. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis

lemma OrdinarySection.difference {B : Box} {A : B.Axis} {v : A.E → ℝ}
    (h : A.OrdinarySection v) {s : B.Y → ℝ} (hs : AnalyticAt ℝ s B.b) :
    ∃ r : B.Y → ℝ,AnalyticAt ℝ r B.b ∧
      ∀ᶠ y in 𝓝 B.b,s y - s (A.graphSection v (A.coords y).1) = ((A.coords y).2 - v (A.coords y).1)*r y := by
  let f := fun y => s y - s (A.graphSection v (A.coords y).1)
  have hc : AnalyticAt ℝ A.coords B.b := (A.e.symm.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hf : AnalyticAt ℝ f B.b := hs.sub ((hs.comp_of_eq h.regular h.origin).comp_of_eq (analyticAt_fst.comp hc) rfl)
  obtain ⟨r,hr,_,he⟩ := h.factor hf (.of_forall fun y => by simp only [comp_apply,f,graphSection,coords_read,sub_self,Pi.zero_apply])
  exact ⟨r,hr,he⟩

end Hilbert16.Elimination.Box.Axis

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B E : Box} {G : StateGraph D B}
  {A : B.Axis} {H : StateGraph D A.rest} {bg₀ : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

theorem Linked.freeze (h : G.Linked bg₀) {v : A.E → ℝ} (hv : AnalyticAt ℝ v A.b) (ht : v A.b = A.t) :
    ∃ (H : StateGraph D A.rest) (bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ), H.c = G.c ∧ G.Frozen H (v ∘ Prod.snd) ∧ H.Linked bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have ha : ∀ᶠ w in A.rest.ranges, AnalyticAt ℝ a w :=
    (tendsto_snd.eventually hv.eventually_analyticAt).mono fun _ hh => hh.comp analyticAt_snd
  have hb : Tendsto a A.rest.ranges (𝓝 A.t) := by
    rw [← ht]
    exact hv.continuousAt.tendsto.comp tendsto_snd
  have hc := Box.tendsto_nearby hb (ha.mono fun _ h => h.continuousAt)
  have he : ∀ᶠ w in A.rest.ranges, AnalyticAt ℝ (G.state ∘ A.plan a) w := by
    filter_upwards [ha,(plan_goes hb).eventually G.analytic] with w ha he
    exact he.comp ((A.analytic _).comp (analyticAt_id.prod ha))
  obtain ⟨H,hh,h₀,hu⟩ := exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (plan_goes hb)) he
  have hr : G.Frozen H a := ⟨hc,(eventually_bind.mpr hu).mono fun w hw => Prod.ext (DFunLike.congr_fun hh w.1) hw⟩
  have hp : H.IndependentBG := by
    intro i hi
    obtain ⟨s,hs,he⟩ := h.probe.independent h.analytic i hi
    have hg : A.OrdinarySection v := ⟨hv,ht⟩
    exact ⟨s ∘ A.graphSection v,hs.comp_of_eq hg.regular hg.origin,
      (hr.state.fun_comp (D.bg i ∘ Prod.snd)).trans (he.comp_tendsto (plan_ambient hc))⟩
  obtain ⟨bg,hbg⟩ := hp.linked
  exact ⟨H,bg,h₀,hr,hbg⟩

def SectionCosts (G : StateGraph D B) (A : B.Axis) (c : Fin (D.n+1) → ℝ) :=
  ∀ i,D.M.dep i → c i = 0 → ∃ s : A.E → ℝ,
    ∀ᶠ w in B.nearby,D.bg i (G.state w) = s (A.coords w.2).1

lemma sectionCosts (G : StateGraph D B) (A : B.Axis) : G.SectionCosts A 1 :=
  fun _ _ hh => (one_ne_zero hh).elim

lemma AxisCosts.sectionCosts {c} (h : G.AxisCosts A c) : G.SectionCosts A c := by
  intro i hi hc
  obtain ⟨s,hs⟩ := h i hi
  exact ⟨s,by simpa only [hc,zero_mul,add_zero] using hs⟩

variable {I : StateGraph D E} {bg : Fin (D.n+1) → ComplexSpace E.Y → ℂ}
  {p : E.X × E.Y → A.rest.X × A.rest.Y} {t : E.Scalar} {v : A.E → ℝ}

theorem SectionCosts.displacements {c} (h : G.SectionCosts A c) (hl : G.Linked bg₀)
    (hv : A.OrdinarySection v) (r : G.Frozen H (v ∘ Prod.snd)) (hi : I.Linked bg)
    (P : H.chart.Slide I bg p) (he : I.push =ᶠ[E.nearby] H.push ∘ p)
    (ht : I.Weighted bg (D.changes c) (t-(v ∘ Prod.snd) ∘ p)) (i : Fin (D.n+1)) :
    I.Weighted bg (D.Chain i) (G.W.Z i.rev ∘ (fun w => A.put (p w,t w)) - I.W.Z i.rev) := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  let u := fun w => A.put (p w,t w)
  have hu : Tendsto t E.nearby (𝓝 A.t) := by
    have hs := (ht.limit (.inl rfl)).add (r.limit.comp P.ambient)
    simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hs
  have hg := A.put_nearby.comp (P.ambient.prodMk hu)
  have ht' : t ∈ (I.presented bg).ring :=
    (I.presented bg).germ ((I.presented bg).ring.add_mem ht.mem (P.apply hi hv.analytic))
      (.of_forall fun _ => sub_add_cancel _ _)
  have he' := (he.trans (r.state.comp_tendsto P.ambient)).symm
  have hf : Prod.fst ∘ (G.push ∘ u) =ᶠ[E.nearby] Prod.fst ∘ I.push := he'.fun_comp Prod.fst
  have hb (j) (hj : D.M.dep j) : I.Weighted bg (D.branch j) (D.bg j ∘ Prod.snd ∘ (G.push ∘ u) - D.bg j ∘ I.state) := by
    by_cases hc : c j = 0
    · obtain ⟨s,hs⟩ := h j hj hc
      refine Weighted.zero.congr ?_
      filter_upwards [hg.eventually hs,((plan_ambient r.limit).comp P.ambient).eventually hs,he'] with w hu hv he
      have hs := congrArg (D.bg j ∘ Prod.snd) he
      change D.bg j (G.state (A.put (p w,v (p w).2))) = D.bg j (I.state w) at hs
      change 0 = D.bg j (G.state (A.put (p w,t w))) - D.bg j (I.state w)
      simp only [comp_apply,Box.Axis.plan,coords_put] at hu hv
      rw [← hs,hu,hv,sub_self]
    obtain ⟨s,hs,he⟩ := hl.probe.independent hl.analytic j hj
    obtain ⟨q,hq,hf⟩ := hv.difference hs
    have ho : Tendsto (Prod.snd ∘ u) E.nearby (𝓝 B.b) :=
      (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)).comp hg
    have hq' : q ∘ Prod.snd ∘ u ∈ (I.presented bg).ring :=
      Operates.pair hi.probe.operates P.ordinary ht' P.ord_limit hu
        (s := q ∘ A.read) (hq.comp_of_eq (analyticAt_const.add (A.e.analyticAt _)) (A.read_coords _))
    have hδ : I.Weighted bg (D.branch j) (t-a ∘ p) := ht.mono fun _ h => .inr ⟨j,hj,hc,h⟩
    refine (hδ.mul hq' (hq.continuousAt.tendsto.comp ho)).congr ?_
    filter_upwards [hg.eventually he,((plan_ambient r.limit).comp P.ambient).eventually he,he',ho.eventually hf] with w hu hv he hf
    have hs := congrArg (D.bg j ∘ Prod.snd) he
    change D.bg j (G.state (A.put (p w,v (p w).2))) = D.bg j (I.state w) at hs
    change (t w - a (p w)) * q (u w).2 = D.bg j (G.state (A.put (p w,t w))) - D.bg j (I.state w)
    simp only [comp_apply,Box.Axis.plan] at hu hv
    rw [← hs,hu,hv]
    simp only [comp_apply,u,coords_put] at hf
    exact hf.symm
  simpa only [W,System.W,Fin.rev_rev,comp_assoc] using hi.branch_offsets hf hb i

end Hilbert16.Insertion.StateGraph

