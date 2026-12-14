module

public import Hilbert16.Flags.ScaledMobile

@[expose] public section

/-! Recertification after the regular solve, including previously
solved state coordinates and all signed directional derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {A : B.Axis}
  {G L : StateGraph D B} {H I : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  {bh : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}
  {a r u : A.rest.Scalar} {K : B.Scalar} {s : ℝ}

def Tracked (G : StateGraph D B) := G.Motion ∧ ∃ L bg,G.Tracks L bg

structure Recovers (G : StateGraph D B) (I : StateGraph D A.rest) (u : A.rest.Scalar) : Prop where
  tracked : I.Tracked
  pull : ∀ F ∈ G.chart.mobile.full,F ∘ A.plan u ∈ I.chart.mobile.full

namespace Tracks
variable (h : G.Tracks L bg) (hm : G.Motion) (hk : K ∈ G.chart.mobile.full)
  (hu : A.RootGraph K u) (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u)
include h hm hk hu he

theorem recover (ht : L.MobileTube H a r) (hh : H.Linked bh)
    (hs : Tendsto ((u-a)/r) A.rest.nearby (𝓝 s)) : G.Recovers I u := by
  have hk' : K ∈ L.chart.mobile.full := by rw [← h.mobile];exact hk
  have hp {F : B.Scalar} (hf : F ∈ G.chart.mobile.full) : F ∘ A.plan u ∈ H.chart.mobile.full := by
    rw [h.mobile] at hf
    exact ht.pull h.linked hk' hu hs hf
  have hv : I.Tracks H bh := by
    refine ⟨hh,?_,?_,?_⟩
    · have hz := (he.fun_comp Prod.fst).trans (h.inputs.comp_tendsto hu.nearby)
      exact hz.trans (ht.frozen.state.symm.fun_comp Prod.fst)
    · intro i
      have ha := ((h.small i).comp hu.nearby).add (ht.root_offsets hs i)
      rw [zero_add] at ha
      refine ha.congr' ?_
      filter_upwards [he.fun_comp (D.W.Z i)] with w hw
      change I.W.Z i w = G.W.Z i (A.plan u w) at hw
      change _ - _ + (_ - _) = I.W.Z i w - H.W.Z i w
      rw [hw]
      exact sub_add_sub_cancel _ _ _
    intro i hi
    have hx : (D.bg i ∘ G.state) ∘ A.plan u ∈ H.chart.mobile.ring := ht.substitute h.linked hk' hu hs (h.stored i hi)
    have hz : (D.bg i ∘ G.state) ∘ A.plan u =ᶠ[A.rest.nearby] D.bg i ∘ I.state := he.symm.fun_comp (D.bg i ∘ Prod.snd)
    intro β T J M bm hl p P
    exact (M.presented bm).germ (hx hl P) (hz.comp_tendsto P.ambient)
  have hp' : ∀ F ∈ G.chart.mobile.full,F ∘ A.plan u ∈ I.chart.mobile.full := by
    intro F hF
    rw [hv.mobile]
    exact hp hF
  exact ⟨⟨hm.restrict he hp',H,bh,hv⟩,hp'⟩

variable {c : Fin (D.n+1) → ℝ} {v : A.E → ℝ}

theorem recover_residual (hc : L.SectionCosts A c) (hv : A.OrdinarySection v)
    (hf : L.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bh)
    (hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.CoversLoss c P.order) :
    G.Recovers I u := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have ha : a ∈ (H.presented bh).ring := mem (hh.probe.presented_ordinary hv.analytic)
  have ht : ∀ᶠ w in A.rest.ranges,ContinuousAt a w :=
    (tendsto_snd.eventually hv.analytic.eventually_analyticAt).mono fun _ hx => hx.continuousAt.comp continuousAt_snd
  have hk' : K ∈ L.chart.mobile.full := by rw [← h.mobile];exact hk
  suffices hz : ∃ (e : Exponent (D.n+1)) (s : ℝ),D.CoversLoss c e ∧
      Tendsto (H.W.normalize e (K ∘ A.plan a)) A.rest.ranges (𝓝 s) by
    obtain ⟨e,s,hp,hd⟩ := hz
    obtain ⟨t,hd⟩ := hf.displacement_limit ht hk' hu hd
    exact h.recover hm hk hu he (hc.tube h.linked hv hf hh hp) hh hd
  rcases hf.residual_order hh ha hk' with hz|⟨⟨P⟩⟩
  · let e : Exponent (D.n+1) := toLex (fun _ => 1)
    refine ⟨e,0,(System.subordinate_fastest one_pos).coversLoss,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hz.filter_mono A.rest.ranges_le_nearby] with w hw
    change 0 = (K ∘ A.plan (v ∘ Prod.snd)) w / H.W.monomial e w
    rw [hw,Pi.zero_apply,zero_div]
  exact ⟨P.order,_,hp P,P.limit.self_of_nhds⟩

theorem recovery_alternative (hc : L.SectionCosts A c) :
    G.Recovers I u ∨ ∃ (v : A.E → ℝ) (H : StateGraph D A.rest) (bh : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ),
      A.OrdinarySection v ∧ L.Frozen H (v ∘ Prod.snd) ∧ H.Linked bh ∧
      ∃ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),0 < P.order ∧ ∃ s,D.changes c s ∧ P.order ≤ D.cost s := by
  have hk' := h.approximates.ring_le hk
  obtain ⟨U,hU,hF⟩ := h.linked.probe.bounded_trim (mem hk') (Box.bounded_of_limit hu.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hv := h.linked.probe.core_limit hU.core hF
  obtain ⟨v,hv,ht,hs⟩ := hu.frozen_limit hv ((h.linked.probe.presented_differentiated hk').limits hg hv)
  obtain ⟨H,bh,_,hf,hl⟩ := h.linked.freeze hv ht
  by_cases hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.CoversLoss c P.order
  · exact .inl (h.recover_residual hm hk hu he hc ⟨hv,ht⟩ hf hl hp)
  push Not at hp
  obtain ⟨P,hp⟩ := hp
  unfold System.CoversLoss at hp
  push Not at hp
  obtain ⟨s,hc,hp⟩ := hp
  exact .inr ⟨v,H,bh,⟨hv,ht⟩,hf,hl,P,P.pos_of_small hs,s,hc,le_of_not_gt hp⟩

end Tracks
end Hilbert16.Insertion.StateGraph


