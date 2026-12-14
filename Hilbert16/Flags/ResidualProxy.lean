module

public import Hilbert16.Flags.Subordinate

@[expose] public section

/-! A residual of subordinate order suffices to recertify
a scalar implicit solution on the frozen background. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {A : B.Axis}
  {H I : StateGraph D A.rest} {v : A.E → ℝ} {a u : A.rest.Scalar} {e : Exponent (D.n+1)}
  {K : B.Scalar} {s : ℝ} {bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}

def Frozen.slide (ha : G.Frozen H a) (hh : H.Linked bg) (hc : a ∈ (H.presented bg).ring) :
    G.chart.Slide H bg (A.plan a) := by
  have he (i : Fin (D.n+1)) : G.W.Z i ∘ A.plan a - H.W.Z i =ᶠ[A.rest.nearby] 0 :=
    (ha.state.mono fun w hw => sub_eq_zero.mpr (congrArg (D.W.Z i) hw.symm))
  have ht : Tendsto Prod.snd A.rest.nearby (𝓝 A.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  refine ⟨plan_ambient ha.limit,plan_goes (ha.limit.mono_left A.rest.ranges_le_nearby),id,strictMono_id,
    fun i h => (H.positive_iff i).mpr ((G.positive_iff i).mp h),
    fun i => (H.presented bg).germ (H.presented bg).ring.zero_mem (he i.rev).symm,
    fun i => tendsto_const_nhds.congr' (he i.rev).symm,fun p => ?_⟩
  exact Operates.pair hh.probe.operates (fun q => mem (hh.probe.presented_ordinary (q.analyticAt _)))
    hc ht ha.limit (s := p ∘ A.read) ((p.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))

theorem Frozen.residual_order (ha : G.Frozen H a) (hh : H.Linked bg) (hc : a ∈ (H.presented bg).ring)
    (hK : K ∈ G.chart.mobile.full) :
    K ∘ A.plan a =ᶠ[A.rest.nearby] 0 ∨ Nonempty (H.W.First (K ∘ A.plan a)) :=
  hh.probe.presented_order ((mem hK) hh (ha.slide hh hc))

lemma Frozen.displacement_limit (ha : G.Frozen H a) (hc : ∀ᶠ w in A.rest.ranges,ContinuousAt a w)
    (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
    (ht : Tendsto (H.W.normalize e (K ∘ A.plan a)) A.rest.ranges (𝓝 s)) :
    ∃ t : ℝ,Tendsto ((u-a)/H.W.monomial e) A.rest.nearby (𝓝 t) := by
  obtain ⟨c,hc₀,hc'⟩ := hu.simple
  obtain ⟨d,hd,he⟩ := hu.secant ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby) hc'
    tendsto_id (ha.limit.mono_left A.rest.ranges_le_nearby)
  refine ⟨-s/c,Box.tendsto_nearby ((ht.neg.div hd hc₀).congr' ?_) ?_⟩
  · filter_upwards [he,hd.eventually_ne hc₀] with w he hn
    change -(A.field K (w,a w)/H.W.monomial e w)/d w = (u w-a w)/H.W.monomial e w
    change A.field K (w,a w) = d w*(a w-u w) at he
    rw [he]
    field_simp
    ring
  have hp := ((H.W.regular_monomial e).analytic H.scales_analytic).filter_mono A.rest.ranges_le_nearby
  filter_upwards [hu.analytic,hc,hp] with w hu hc hp
  exact (hu.continuousAt.sub hc).div hp.continuousAt (H.W.pos e w).ne'

theorem AffineAxis.residual_proxy (h : G.AffineAxis A) (ha : G.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bg)
    (hc : AnalyticAt ℝ v A.b) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
    (hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.Subordinate P.order)
    (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : I.Approximates H bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have hv : a ∈ (H.presented bg).ring := mem (hh.probe.presented_ordinary hc)
  have hc' : ∀ᶠ w in A.rest.ranges,ContinuousAt a w :=
    (tendsto_snd.eventually hc.eventually_analyticAt).mono fun _ hx => hx.continuousAt.comp continuousAt_snd
  suffices ht : ∃ (e : Exponent (D.n+1)) (s : ℝ), D.Subordinate e ∧
      Tendsto (H.W.normalize e (K ∘ A.plan a)) A.rest.ranges (𝓝 s) by
    obtain ⟨e,s,hp,ht⟩ := ht
    obtain ⟨t,ht⟩ := ha.displacement_limit hc' hK hu ht
    exact h.center_proxy ha hh hv (H.width_power hp) hK hu ht he
  rcases ha.residual_order hh hv hK with hz|⟨⟨P⟩⟩
  · let e : Exponent (D.n+1) := toLex (fun _ => 1)
    refine ⟨e,0,System.subordinate_fastest one_pos,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hz.filter_mono A.rest.ranges_le_nearby] with w hw
    change 0 = (K ∘ A.plan (v ∘ Prod.snd)) w / H.W.monomial e w
    rw [hw,Pi.zero_apply,zero_div]
  exact ⟨P.order,_,hp P,P.limit.self_of_nhds⟩

theorem AffineAxis.bounded_residual (h : G.AffineAxis A) (ha : G.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bg)
    (hc : AnalyticAt ℝ v A.b) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
    (he : D.Subordinate e) (hb : A.rest.BoundedValues (H.W.normalize e (K ∘ A.plan (v ∘ Prod.snd))))
    (hi : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : I.Approximates H bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have hv : a ∈ (H.presented bg).ring := mem (hh.probe.presented_ordinary hc)
  have hc' : ∀ᶠ w in A.rest.ranges,ContinuousAt a w :=
    (tendsto_snd.eventually hc.eventually_analyticAt).mono fun _ hx => hx.continuousAt.comp continuousAt_snd
  have hp : H.Presented (incline A.rest.Y) bg Prod.snd (K ∘ A.plan a) := (mem hK) hh (ha.slide hh hv)
  obtain ⟨U,hU,hf⟩ := hh.probe.bounded_trim (hp.normalize e) hb
  have ht := hh.probe.core_limit hU.core hf
  obtain ⟨t,ht⟩ := ha.displacement_limit hc' hK hu ht.self_of_nhds
  exact h.center_proxy ha hh hv (H.width_power he) hK hu ht hi

end Hilbert16.Insertion.StateGraph
