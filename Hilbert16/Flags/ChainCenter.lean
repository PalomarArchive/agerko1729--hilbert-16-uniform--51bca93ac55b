module

public import Hilbert16.Flags.ChainWidth

@[expose] public section

/-! Solving on a tube whose width covers the cost of each active chain. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {A : B.Axis} {H I : StateGraph D A.rest}
  {a r u : A.rest.Scalar} {K : B.Scalar} {s : ℝ} {bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}
  {v : A.E → ℝ} {e : Exponent (D.n+1)} {C : Fin (D.n+1) → ℝ}

section
variable (h : G.AxisCosts A C) (ha : G.Frozen H a) (hh : H.Linked bg)
  (hc : a ∈ (H.presented bg).ring) (hr : H.Weighted bg (D.changes C) r)

def AxisCosts.trial (P : Parameter) : G.chart.Slide (P.graph H) (P.background H bg) (trialAt P A a r) := by
  let J := A.rest
  let I := P.graph H
  let bh := P.background H bg
  let t : (P.box J).Scalar := a ∘ P.old J + (r ∘ P.old J) * P.value J
  have hi := P.linked H hh
  have hv : (P.value J : (P.box J).Scalar) ∈ (I.presented bh).ring := mem (hi.probe.presented_ordinary analyticAt_snd)
  have ht := Box.tendsto_nearby (P.values J) (.of_forall fun _ => (P.value J).continuous.continuousAt)
  have hd := (P.weighted hr).mul hv ht
  have hg : I.Weighted bh (D.changes C) (t-a ∘ P.old J) := by
    unfold t
    rw [add_sub_cancel_left]
    exact hd
  have hs := h.displacements ha hi (P.cover H).ambient (.rfl) hg
  have hu : Tendsto t (P.box J).nearby (𝓝 A.t) := by
    have hv := (ha.limit.comp (P.cover H).ambient).add (hd.limit (.inl rfl))
    rw [add_zero] at hv
    exact hv
  have ht : t ∈ (I.presented bh).ring := (I.presented bh).ring.add_mem (P.presented hc) hd.1
  refine ⟨A.put_nearby.comp ((P.cover H).ambient.prodMk hu),
    A.put_limit.comp ((P.goes J).prodMk (hu.mono_left (P.box J).ranges_le_nearby)),id,strictMono_id,
    fun i h => (I.positive_iff i).mpr ((G.positive_iff i).mp h),fun i => (hs i).1,fun i => (hs i).limit (.nil _),fun p => ?_⟩
  have q := (P.cover H).slide hi
  exact Operates.pair hi.probe.operates q.ordinary ht q.ord_limit hu
    (s := p ∘ A.read) ((p.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))

include h ha hh hc hr in
theorem AxisCosts.scaled_equation (P : Parameter) (hi : r⁻¹ ∈ (H.presented bg).ring)
    {K : B.Scalar} (hK : K ∈ G.chart.mobile.full) :
    A.scaled K a r ∘ P.split A.rest ∈ ((P.graph H).presented (P.background H bg)).ring := by
  have hp := (mem hK) (P.linked H hh) (h.trial ha hh hc hr P)
  let S := (P.graph H).presented (P.background H bg)
  refine S.germ (S.ring.mul_mem hp (P.presented hi)) (.of_forall fun _ => ?_)
  exact (div_eq_mul_inv _ _).symm


end

section
variable (h : G.AxisCosts A C) (ha : G.Frozen H a) (hh : H.Linked bg) (hc : a ∈ (H.presented bg).ring)
  (hr : H.WeightedWidth bg C r) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
  (hs : Tendsto ((u-a)/r) A.rest.nearby (𝓝 s))
include h ha hh hc hr hK hu hs

theorem AxisCosts.scaled_root : (u-a)/r ∈ (H.presented bg).ring := by
  let P : Parameter := ⟨id,strictMono_id,fun _ => s,s,tendsto_const_nhds⟩
  let J := A.rest
  let V := A.scaled K a r ∘ P.split J
  obtain ⟨c,hc₀,hc'⟩ := hu.simple
  let f := fun t : ℝ => c*(t-s)
  have hl (t : ℝ) : Tendsto (A.scaled K a r) (A.rest.ranges ×ˢ 𝓝 t) (𝓝 (f t)) :=
    hu.scaled_limit ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby) hc'
      (ha.limit.mono_left J.ranges_le_nearby) ((hr.small.limit (.inl rfl)).mono_left J.ranges_le_nearby)
      (hr.nonzero.filter_mono J.ranges_le_nearby) (hs.mono_left J.ranges_le_nearby) t
  have hx : Tendsto V (P.box J).ranges (𝓝 0) := by
    have ht := (hl s).comp ((P.goes J).prodMk (P.values J))
    simp only [f,sub_self,mul_zero] at ht
    exact ht
  have hv := h.scaled_equation ha hh hc hr.small P hr.inverse hK
  have hz : ∀ᶠ w in J.nearby, V (P.sectionAt ((u-a)/r) w) = 0 := by
    filter_upwards [hr.nonzero,hu.zero] with w hw he
    change A.field K (w,a w + r w * ((u w - a w) / r w)) / r w = 0
    rw [mul_div_cancel₀ _ hw,add_sub_cancel]
    exact div_eq_zero_iff.mpr (Or.inl he)
  have hd : deriv f s ≠ 0 := by
    have he := (((hasDerivAt_id s).sub_const s).const_mul c).deriv
    change deriv f s = c * 1 at he
    rw [he,mul_one]
    exact hc₀
  have ht : ∀ᶠ t in 𝓝 s,Tendsto (fun w => V (P.join J (w,t))) J.ranges (𝓝 (f t)) :=
    .of_forall fun t => (hl t).comp (tendsto_id.prodMk tendsto_const_nhds)
  exact P.signed_section hh hv hx hz hs ht hd (F := P.value J)
    (mem ((P.linked H hh).probe.presented_ordinary analyticAt_snd))

theorem AxisCosts.root_increment : H.Weighted bg (D.changes C) (u-a) :=
  (hr.small.mul (h.scaled_root ha hh hc hr hK hu hs) hs).congr (hr.nonzero.mono fun _ hx => mul_div_cancel₀ _ hx)

theorem AxisCosts.center_proxy (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) :
    I.Approximates H bg := by
  have hf := h.root_increment ha hh hc hr hK hu hs
  have hd := h.displacements ha hh tendsto_id .rfl hf
  have hg (i : Fin (D.n+1)) : H.Weighted bg (D.Chain i.rev) (I.W.Z i - H.W.Z i) := by
    have hv := hd i.rev
    rw [Fin.rev_rev] at hv
    exact hv.congr ((he.symm.fun_comp (D.W.Z i)).sub .rfl)
  exact ⟨hh,fun i => (hg i).1,fun i => (hg i).limit (.nil _)⟩


end

theorem AxisCosts.residual_proxy (h : G.AxisCosts A C) (ha : G.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bg)
    (hc : AnalyticAt ℝ v A.b) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
    (hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.CoversLoss C P.order)
    (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : I.Approximates H bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have hv : a ∈ (H.presented bg).ring := mem (hh.probe.presented_ordinary hc)
  have hc' : ∀ᶠ w in A.rest.ranges,ContinuousAt a w :=
    (tendsto_snd.eventually hc.eventually_analyticAt).mono fun _ hx => hx.continuousAt.comp continuousAt_snd
  suffices ht : ∃ (e : Exponent (D.n+1)) (s : ℝ), D.CoversLoss C e ∧
      Tendsto (H.W.normalize e (K ∘ A.plan a)) A.rest.ranges (𝓝 s) by
    obtain ⟨e,s,hp,ht⟩ := ht
    obtain ⟨t,ht⟩ := ha.displacement_limit hc' hK hu ht
    exact h.center_proxy ha hh hv (H.weighted_width hp) hK hu ht he
  rcases ha.residual_order hh hv hK with hz|⟨⟨P⟩⟩
  · let e : Exponent (D.n+1) := toLex (fun _ => 1)
    refine ⟨e,0,(System.subordinate_fastest one_pos).coversLoss,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hz.filter_mono A.rest.ranges_le_nearby] with w hw
    change 0 = (K ∘ A.plan (v ∘ Prod.snd)) w / H.W.monomial e w
    rw [hw,Pi.zero_apply,zero_div]
  exact ⟨P.order,_,hp P,P.limit.self_of_nhds⟩

theorem AxisCosts.bounded_residual (h : G.AxisCosts A C) (ha : G.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bg)
    (hc : AnalyticAt ℝ v A.b) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
    (he : D.CoversLoss C e) (hb : A.rest.BoundedValues (H.W.normalize e (K ∘ A.plan (v ∘ Prod.snd))))
    (hi : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : I.Approximates H bg := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have hv : a ∈ (H.presented bg).ring := mem (hh.probe.presented_ordinary hc)
  have hc' : ∀ᶠ w in A.rest.ranges,ContinuousAt a w :=
    (tendsto_snd.eventually hc.eventually_analyticAt).mono fun _ hx => hx.continuousAt.comp continuousAt_snd
  have hp : H.Presented (incline A.rest.Y) bg Prod.snd (K ∘ A.plan a) := (mem hK) hh (ha.slide hh hv)
  obtain ⟨U,hU,hf⟩ := hh.probe.bounded_trim (hp.normalize e) hb
  have ht := hh.probe.core_limit hU.core hf
  obtain ⟨t,ht⟩ := ha.displacement_limit hc' hK hu ht.self_of_nhds
  exact h.center_proxy ha hh hv (H.weighted_width he) hK hu ht hi


end Hilbert16.Insertion.StateGraph


namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H₀ : StateGraph D B} {A : B.Axis}
  {I : StateGraph D A.rest} {u : A.rest.Scalar} {K : B.Scalar} {bg₀ : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

theorem AxisCosts.residual_alternative {c} (hc₀ : G.AxisCosts A c) (h : G.AffineAxis A) (hh : G.Approximates H₀ bg₀)
    (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u) (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) :
    ∃ (v : A.E → ℝ) (H : StateGraph D A.rest) (bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ),
      AnalyticAt ℝ v A.b ∧ v A.b = A.t ∧ G.Frozen H (v ∘ Prod.snd) ∧ H.Linked bg ∧
      (I.Approximates H bg ∨ ∃ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),
        0 < P.order ∧ ∃ s,D.changes c s ∧ P.order ≤ D.cost s) := by
  have hK' := hh.ring_le hK
  obtain ⟨U,hU,hF⟩ := hh.linked.probe.bounded_trim (mem hK') (Box.bounded_of_limit hu.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hc := hh.linked.probe.core_limit hU.core hF
  obtain ⟨v,hv,ht,hs⟩ := hu.frozen_limit hc ((hh.linked.probe.presented_differentiated hK').limits hg hc)
  obtain ⟨H,bg,_,hf,hl⟩ := h.freeze hv ht
  refine ⟨v,H,bg,hv,ht,hf,hl,?_⟩
  by_cases hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.CoversLoss c P.order
  · exact .inl (hc₀.residual_proxy hf hl hv hK hu hp he)
  push Not at hp
  obtain ⟨P,hp⟩ := hp
  unfold System.CoversLoss at hp
  push Not at hp
  obtain ⟨s,hc,hp⟩ := hp
  exact .inr ⟨P,P.pos_of_small hs,s,hc,le_of_not_gt hp⟩

end Hilbert16.Insertion.StateGraph
