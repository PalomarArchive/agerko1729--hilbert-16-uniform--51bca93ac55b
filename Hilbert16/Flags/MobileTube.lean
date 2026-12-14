module

public import Hilbert16.Flags.SectionCosts

@[expose] public section

/-! Transport of all presentations through a shrinking
tube when the scales vary by vanishing amounts across it. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α β : Type} {D : System α} {V : System β} {B J : Box}
  {A : B.Axis} {G : StateGraph D B} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  {bh : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}
  {a r : A.rest.Scalar} {v : A.E → ℝ} {c : Fin (D.n+1) → ℝ} {e : Exponent (D.n+1)}

structure MobileTube (G : StateGraph D B) (H : StateGraph D A.rest) (a r : A.rest.Scalar) : Prop where
  frozen : G.Frozen H a
  center : a ∈ H.chart.mobile.ring
  width : r ∈ H.chart.mobile.ring
  inverse : r⁻¹ ∈ H.chart.mobile.ring
  nonzero : ∀ᶠ w in A.rest.nearby,r w ≠ 0
  limit : Tendsto r A.rest.nearby (𝓝 0)
  along : ∀ (P : Parameter) i,Tendsto (G.W.Z i ∘ trialAt P A a r - H.W.Z i ∘ P.old A.rest)
    (P.box A.rest).nearby (𝓝 0)

theorem SectionCosts.tube (h : G.SectionCosts A c) (hl : G.Linked bg)
    (hv : A.OrdinarySection v) (hf : G.Frozen H (v ∘ Prod.snd)) (hh : H.Linked bh)
    (he : D.CoversLoss c e) : G.MobileTube H (v ∘ Prod.snd) (H.W.monomial e) := by
  let J := A.rest
  let a : J.Scalar := v ∘ Prod.snd
  let r := H.W.monomial e
  have hw := H.weighted_width (bg := bh) he
  refine ⟨hf,mem (Chart.mobile_ordinary (C := H.chart) hv.analytic),Chart.mobile_power (C := H.chart) e,
    ?_,hw.nonzero,hw.small.limit (.inl rfl),?_⟩
  · refine H.chart.mobile.germ (Chart.mobile_power (C := H.chart) (-e)) (.of_forall fun w => ?_)
    change H.W.monomial (-e) w = (H.W.monomial e w)⁻¹
    simp only [Scales.monomial,Scales.charge_neg,Pi.neg_apply,neg_neg,Real.exp_neg,inv_inv]
  intro P i
  let I := P.graph H
  let bd := P.background H bh
  let t : (P.box J).Scalar := a ∘ P.old J + (r ∘ P.old J) * P.value J
  have hi := P.linked H hh
  have hu : (P.value J : (P.box J).Scalar) ∈ (I.presented bd).ring := mem (hi.probe.presented_ordinary analyticAt_snd)
  have ht := Box.tendsto_nearby (P.values J) (.of_forall fun _ => (P.value J).continuous.continuousAt)
  have hg : I.Weighted bd (D.changes c) (t-a ∘ P.old J) := by
    unfold t
    rw [add_sub_cancel_left]
    exact (P.weighted hw.small).mul hu ht
  have hs := h.displacements hl hv hf hi ((P.cover H).slide hi) .rfl hg i.rev
  rw [Fin.rev_rev] at hs
  exact hs.limit (.nil _)

def tubeAt (A : B.Axis) (a r : A.rest.Scalar) {X : Type*}
    (p : X → A.rest.X × A.rest.Y) (z : X → ℝ) (w : X) :=
  A.put (p w,a (p w) + r (p w) * z w)

namespace MobileTube
variable (h : G.MobileTube H a r)
include h

lemma offsets {X : Type*} {l : Filter X} {p : X → A.rest.X × A.rest.Y} {z : X → ℝ} {s : ℝ}
    (hp : Tendsto p l A.rest.nearby) (hz : Tendsto z l (𝓝 s)) (i : Fin (D.n+1)) :
    Tendsto (G.W.Z i ∘ tubeAt A a r p z - H.W.Z i ∘ p) l (𝓝 0) := by
  let Q : Parameter := ⟨id,strictMono_id,fun _ => s,s,tendsto_const_nhds⟩
  have hk := (h.along Q i).comp ((Q.join_nearby A.rest).comp (hp.prodMk hz))
  exact hk.congr' (.of_forall fun _ => rfl)

variable {I : StateGraph V J} {bd : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {p : J.X × J.Y → A.rest.X × A.rest.Y} {z : J.Scalar} {s : ℝ}

def slide (hl : G.Linked bg) (hi : I.Linked bd) (P : H.chart.Slide I bd p)
    (hz : z ∈ (I.presented bd).ring) (ht : Tendsto z J.nearby (𝓝 s)) :
    G.chart.Slide I bd (tubeAt A a r p z) := by
  let t := a ∘ p + (r ∘ p) * z
  have hu : Tendsto t J.nearby (𝓝 A.t) := by
    have hw := (h.frozen.limit.comp P.ambient).add ((h.limit.comp P.ambient).mul ht)
    rw [zero_mul,add_zero] at hw
    exact hw
  have hv : t ∈ (I.presented bd).ring := (I.presented bd).ring.add_mem (h.center hi P)
    ((I.presented bd).ring.mul_mem (h.width hi P) hz)
  let q := tubeAt A a r p z
  have hq : Tendsto q J.nearby B.nearby := A.put_nearby.comp (P.ambient.prodMk hu)
  have hg : Tendsto q J.ranges B.ranges := A.put_limit.comp (P.goes.prodMk (hu.mono_left J.ranges_le_nearby))
  have ho (f : B.Y →L[ℝ] ℝ) : (f ∘ Prod.snd) ∘ q ∈ (I.presented bd).ring :=
    Operates.pair hi.probe.operates P.ordinary hv P.ord_limit hu
      (s := f ∘ A.read) ((f.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))
  exact hi.exchange P hq ((h.frozen.state.symm.comp_tendsto P.ambient).fun_comp Prod.fst)
    (h.offsets P.ambient ht) (fun _ hh => hl.ordinary_background hi hq ho hh) hg ho

end MobileTube
end Hilbert16.Insertion.StateGraph

