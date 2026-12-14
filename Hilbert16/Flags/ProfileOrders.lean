module

public import Hilbert16.Flags.ProfileCancel

@[expose] public section

/-!
If a regular restriction has neither an identity nor a first
coefficient, finite cancellation gives an infinite strictly
increasing sequence of ambient orders. The restricted field
vanishes at every one of these relative orders.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H : StateGraph D B} {A : B.Axis}
  {I : StateGraph D A.rest} {u : A.rest.Scalar} {K F : B.Scalar} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

structure Representative (G : StateGraph D B) (K F : B.Scalar) where
  term : B.Scalar
  multiplier : B.Scalar
  regular : G.W.Regular multiplier
  member : term ∈ G.chart.mobile.full
  actual : term = F - multiplier * K
  first : G.W.First term

variable (h : G.ProfileRestriction A I K u) (hh : G.Approximates H bg)
include h

theorem Representative.same (R : G.Representative K F) :
    R.term ∘ A.plan u =ᶠ[A.rest.nearby] F ∘ A.plan u := by
  rw [R.actual]
  filter_upwards [h.root.zero] with w hw
  change K (A.plan u w) = 0 at hw
  simp only [comp_apply,Pi.sub_apply,Pi.mul_apply,hw,mul_zero,sub_zero]

variable (hn : ¬ I.Decided (F ∘ A.plan u))
include hh hn

lemma ProfileRestriction.initial_rep (hF : F ∈ G.chart.mobile.full) : Nonempty (G.Representative K F) := by
  rcases hh.order (mem hF) with hz|⟨⟨P⟩⟩
  · exact (hn (.inl (hz.comp_tendsto h.root.nearby))).elim
  exact ⟨⟨F,0,G.W.regular_const 0,hF,by simp,P⟩⟩

lemma Representative.extend (R : G.Representative K F) :
    ∃ S : G.Representative K F,R.first.order < S.first.order := by
  rcases h.progress hh R.member R.first with ht|⟨s,f,Q,hs,hf,he,hq⟩
  · exact (hn (ht.congr (R.same h))).elim
  let p := G.W.monomial R.first.order * (s ∘ Prod.snd)
  have hp := (G.W.regular_monomial R.first.order).mul (G.W.regular_ordinary hs)
  have hr : f = F - (R.multiplier+p)*K := by
    change f = R.term - p*K at he
    rw [he,R.actual,add_mul,sub_add_eq_sub_sub]
  exact ⟨⟨f,_,R.regular.add hp,hf,hr,Q⟩,hq⟩

lemma Representative.small (R : G.Representative K F) :
    A.rest.Small (I.W.normalize R.first.order (F ∘ A.plan u)) := by
  obtain ⟨g,hg,hk⟩ := (hh.linked.probe.presented_differentiated (hh.ring_le h.pivot)).bounded
    (Box.bounded_of_limit h.root.base)
  obtain ⟨v,hv,ht,hs⟩ := h.root.frozen_limit hg hk
  have hu := h.root.converges_frozen hk.analytic hv ht hs
  have hd : A.OrdinarySection v := ⟨hv,ht⟩
  have he : R.first.coeff ∘ A.graphSection v =ᶠ[𝓝 A.b] 0 := by
    by_contra hh
    obtain ⟨Q,_⟩ := hd.restriction hu R.first h.aligned hh
    exact hn (.inr ⟨Q.congr ((R.same h).filter_mono A.rest.ranges_le_nearby)⟩)
  have ha := (R.same h).div (h.aligned.monomial R.first.order)
  filter_upwards [hd.converges hu R.first.limit,he,Box.ordinary_near (ha.filter_mono A.rest.ranges_le_nearby)]
    with y ht he ha
  rw [he,Pi.zero_apply] at ht
  exact ht.congr' ha

omit hn in
theorem ProfileRestriction.first_or_ascending (hF : F ∈ G.chart.mobile.full) :
    I.Decided (F ∘ A.plan u) ∨ ∃ R : ℕ → G.Representative K F,StrictMono (fun i => (R i).first.order) ∧
      ∀ i,A.rest.Small (I.W.normalize (R i).first.order (F ∘ A.plan u)) := by
  by_cases hn : I.Decided (F ∘ A.plan u)
  · exact .inl hn
  obtain ⟨S⟩ := h.initial_rep hh hn hF
  choose T ht using fun R => Representative.extend h hh hn R
  let R := fun i => T^[i] S
  refine .inr ⟨R,strictMono_nat_of_lt_succ fun i => ?_,fun i => (R i).small h hh hn⟩
  rw [show R (i+1) = T (R i) from iterate_succ_apply' _ _ _]
  exact ht _

end Hilbert16.Insertion.StateGraph
