module

public import Hilbert16.Flags.ProfileIdeal

@[expose] public section

/-! At a regular implicit restriction a surviving profile
retains its leading order. A vanishing profile can be
cancelled by a signed multiple of the pivot equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags
variable {n : ℕ} {B : Box} {A : B.Axis} {u : A.rest.Scalar} {v : A.E → ℝ} {F K : B.Scalar}
  {g : B.Y → ℝ} {W : Scales B n} {V : Scales A.rest n}

lemma Scales.normalize_twice (s t : Exponent n) : W.normalize s (W.normalize t F) = W.normalize (t+s) F := by
  funext w
  simp only [Scales.normalize,Pi.div_apply,Scales.add,Pi.mul_apply,div_div]

def Scales.First.shifted (P : W.First F) (e : Exponent n) : W.First (W.normalize e F) where
  order := P.order-e
  coeff := P.coeff
  nonzero := P.nonzero
  analytic := P.analytic
  limit := by rw [Scales.normalize_twice,add_sub_cancel];exact P.limit

lemma Scales.First.exceeds (P : W.First F) {e : Exponent n} (h : B.Small (W.normalize e F)) :
    e < P.order := sub_pos.mp ((P.shifted e).pos_of_small h)

namespace Box.Axis.OrdinarySection
variable (h : A.OrdinarySection v) (hu : A.rest.Converges u v) (P : W.First F)
include h hu P

theorem restriction (ha : A.Aligned W V u) (hn : ¬ P.coeff ∘ A.graphSection v =ᶠ[𝓝 A.b] 0) :
    ∃ Q : V.First (F ∘ A.plan u),Q.order = P.order ∧ Q.coeff = P.coeff ∘ A.graphSection v := by
  refine ⟨⟨P.order,_,P.analytic.comp_of_eq h.regular h.origin,hn,?_⟩,rfl,rfl⟩
  filter_upwards [h.converges hu P.limit,Box.ordinary_near ((ha.monomial P.order).filter_mono A.rest.ranges_le_nearby)]
    with y ht he
  exact ht.congr' (he.mono fun _ hx => congrArg (_ / ·) hx)

theorem cancellation (hr : A.RootGraph K u) (hg : B.Converges K g) (hk : B.Limits K g)
    (he : P.coeff ∘ A.graphSection v =ᶠ[𝓝 A.b] 0) :
    ∃ s : B.Y → ℝ,AnalyticAt ℝ s B.b ∧
      B.Small (W.normalize P.order (F - W.monomial P.order * (s ∘ Prod.snd) * K)) := by
  obtain ⟨s,hs,hg'⟩ := h.ideal P.analytic he hk.ordinary (h.vanishes hu hg hr.zero) (hr.profile hk).2
  refine ⟨s,hs,?_⟩
  filter_upwards [P.limit,hs.eventually_analyticAt,hg,hg'] with y hp hs hg he
  have hy := hp.sub ((hs.continuousAt.tendsto.comp tendsto_snd).mul hg)
  rw [he,Pi.mul_apply,sub_self] at hy
  refine hy.congr' (.of_forall fun w => ?_)
  simp only [Scales.normalize,Pi.div_apply,Pi.mul_apply,Pi.sub_apply,comp_apply]
  field_simp [(W.pos P.order w).ne']

end Box.Axis.OrdinarySection
end Hilbert16.Elimination

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H : StateGraph D B} {A : B.Axis}
  {I : StateGraph D A.rest} {u : A.rest.Scalar} {K F : B.Scalar} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

structure ProfileRestriction (G : StateGraph D B) (A : B.Axis) (I : StateGraph D A.rest) (K : B.Scalar)
    (u : A.rest.Scalar) : Prop where
  motion : G.Motion
  pivot : K ∈ G.chart.mobile.full
  root : A.RootGraph K u
  aligned : A.Aligned G.W I.W u

def Decided (G : StateGraph D B) (F : B.Scalar) := F =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First F)

lemma Decided.congr {f : B.Scalar} (h : G.Decided F) (he : F =ᶠ[B.nearby] f) : G.Decided f := by
  rcases h with h|⟨⟨P⟩⟩
  · exact .inl (he.symm.trans h)
  exact .inr ⟨P.congr (he.filter_mono B.ranges_le_nearby)⟩

variable (h : G.ProfileRestriction A I K u) (hh : G.Approximates H bg)
include h hh

theorem ProfileRestriction.progress (hF : F ∈ G.chart.mobile.full) (P : G.W.First F) :
    I.Decided (F ∘ A.plan u) ∨
    ∃ (s : B.Y → ℝ) (f : B.Scalar) (Q : G.W.First f),AnalyticAt ℝ s B.b ∧ f ∈ G.chart.mobile.full ∧
      f = F - G.W.monomial P.order * (s ∘ Prod.snd) * K ∧ P.order < Q.order := by
  obtain ⟨g,hg,hk⟩ := (hh.linked.probe.presented_differentiated (hh.ring_le h.pivot)).bounded
    (Box.bounded_of_limit h.root.base)
  obtain ⟨v,hv,ht,hs⟩ := h.root.frozen_limit hg hk
  have hu := h.root.converges_frozen hk.analytic hv ht hs
  have hd : A.OrdinarySection v := ⟨hv,ht⟩
  by_cases he : P.coeff ∘ A.graphSection v =ᶠ[𝓝 A.b] 0
  swap
  · obtain ⟨Q,_⟩ := hd.restriction hu P h.aligned he
    exact .inl (.inr ⟨Q⟩)
  obtain ⟨s,hs,he⟩ := hd.cancellation hu P h.root hg hk he
  let R := G.chart.mobile.full
  let f := F - G.W.monomial P.order * (s ∘ Prod.snd) * K
  have hf : f ∈ R := R.sub_mem hF (R.mul_mem
    (R.mul_mem (h.motion.recording.monomial P.order) (G.chart.mobile_ordinary hs)) h.pivot)
  rcases hh.order (mem hf) with hz|⟨⟨Q⟩⟩
  · left;left
    filter_upwards [h.root.nearby.eventually hz,h.root.zero] with w hw he
    change K (A.plan u w) = 0 at he
    simpa only [f,comp_apply,Pi.mul_apply,Pi.sub_apply,he,mul_zero,sub_zero,Pi.zero_apply] using hw
  exact .inr ⟨s,f,Q,hs,hf,rfl,Q.exceeds he⟩

end Hilbert16.Insertion.StateGraph
