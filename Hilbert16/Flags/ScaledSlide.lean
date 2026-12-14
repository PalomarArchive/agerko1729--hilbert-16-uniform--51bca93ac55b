module

public import Hilbert16.Flags.FrozenAxis
public import Hilbert16.Flags.ScaledTrial

@[expose] public section

/-! Testing the independent pivot after shrinking its unknown
by a represented width. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box}

lemma Parameter.increment (P : Parameter) {G : StateGraph D B} {bg} {f : B.Scalar}
    (h : G.Increment bg f) : (P.graph G).Increment (P.background G bg) (f ∘ P.old B) := by
  refine ⟨P.presented (G := G) (bg := bg) h.1,?_⟩
  have he : (P.graph G).dependentLevels = fun i => G.dependentLevels i ∘ P.old B := by
    funext i w
    rfl
  unfold StateGraph.Offset
  rw [he]
  exact OffsetDecay.pull (Z := G.dependentLevels) (l := B.nearby) (g := P.old B) h.2 (P.cover G).ambient

namespace StateGraph
variable {G : StateGraph D B} {A : B.Axis} {H : StateGraph D A.rest} {a r : A.rest.Scalar}
  {bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}

def trialAt (P : Parameter) (A : B.Axis) (a r : A.rest.Scalar) (w : (P.box A.rest).X × (P.box A.rest).Y) :=
  A.put (P.old A.rest w,a (P.old A.rest w)+r (P.old A.rest w)*P.value A.rest w)

variable (h : G.AffineAxis A) (ha : G.Frozen H a) (hh : H.Linked bg)
  (hc : a ∈ (H.presented bg).ring) (hr : H.Increment bg r)

def AffineAxis.trial (P : Parameter) : G.chart.Slide (P.graph H) (P.background H bg) (trialAt P A a r) := by
  let J := A.rest
  let I := P.graph H
  let bh := P.background H bg
  let t : (P.box J).Scalar := a ∘ P.old J + (r ∘ P.old J) * P.value J
  have hi := P.linked H hh
  have hv : (P.value J : (P.box J).Scalar) ∈ (I.presented bh).ring := mem (hi.probe.presented_ordinary analyticAt_snd)
  have ht := Box.tendsto_nearby (P.values J) (.of_forall fun _ => (P.value J).continuous.continuousAt)
  have hd := (P.increment hr).mul hv ht
  have hg : I.Increment bh (t-a ∘ P.old J) := by
    unfold t
    rw [add_sub_cancel_left]
    exact hd
  have hs := h.displacements ha hi (P.cover H).ambient (.rfl) hg
  have hu : Tendsto t (P.box J).nearby (𝓝 A.t) := by
    have hv := (ha.limit.comp (P.cover H).ambient).add hd.limit
    rw [add_zero] at hv
    exact hv
  have ht : t ∈ (I.presented bh).ring := (I.presented bh).ring.add_mem (P.presented hc) hd.1
  refine ⟨A.put_nearby.comp ((P.cover H).ambient.prodMk hu),
    A.put_limit.comp ((P.goes J).prodMk (hu.mono_left (P.box J).ranges_le_nearby)),id,strictMono_id,
    fun i h => (I.positive_iff i).mpr ((G.positive_iff i).mp h),fun i => (hs i).1,fun i => (hs i).limit,fun p => ?_⟩
  have q := (P.cover H).slide hi
  exact Operates.pair hi.probe.operates q.ordinary ht q.ord_limit hu
    (s := p ∘ A.read) ((p.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))

include h ha hh hc hr in
theorem AffineAxis.scaled_equation (P : Parameter) (hi : r⁻¹ ∈ (H.presented bg).ring)
    {K : B.Scalar} (hK : K ∈ G.chart.mobile.full) :
    A.scaled K a r ∘ P.split A.rest ∈ ((P.graph H).presented (P.background H bg)).ring := by
  have hp := (mem hK) (P.linked H hh) (h.trial ha hh hc hr P)
  let S := (P.graph H).presented (P.background H bg)
  refine S.germ (S.ring.mul_mem hp (P.presented hi)) (.of_forall fun _ => ?_)
  exact (div_eq_mul_inv _ _).symm

end StateGraph
end Hilbert16.Insertion



