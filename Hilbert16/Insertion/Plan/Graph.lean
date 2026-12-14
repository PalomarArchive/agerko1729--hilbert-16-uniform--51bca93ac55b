module

public import Hilbert16.Insertion.Plan.Finish
public import Hilbert16.Insertion.Plan.Axis
public import Hilbert16.Insertion.Plan.Divisor

@[expose] public section

/-! Pass through a regular graph solve, including anchors only negligibly far from the graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}


variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}

namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules)
include hb hs d r
variable {G : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph G t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ A.plan t ∈ K.algebra H.chart)
    (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include ht he hp hm

set_option maxHeartbeats 800000 in
theorem graph (hu : u.Certified) (ho : s.Ordered) (hr : s.Regular b)
    (hc : Insertion.Certified (D:=X.chart) K (u.W.ring S) L u.p G)
    (hf : G ∈ K.algebra X.chart) {P : A.rest.Scalar} (hP : P ∈ K.algebra H.chart)
    (hc' : Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ A.plan t) P)
    {k : ℕ} (hk : 0 < k) (hed : ∀ᶠ z in A.rest.nearby, |F (A.plan t z)|^k ≤ |P z|)
    (hi : Finishes B S (Vertex.of hh) P L) : Nonempty (u.Finish F) := by
  obtain ⟨e,hden⟩ := u.certified_equation hc
  have hd : Cleared.Preserves (u.W.ring S) X.chart H.chart L L u.p (A.plan t) :=
    fun _ _ h => h.near r ht he hm
  have hj : ∀ f ∈ ({P} : (Vertex.of hh).fields), Insertion.Certified (D:=H.chart) K (u.W.ring S) L (u.p ∘ A.plan t) f := by
    rintro _ rfl; exact hc'
  have hT := fun f h => (hj f h).cleared
  let v := u.restrict hb hs ht hh he hc.cleared hd hT
  let T := s.solve hb hs ht hh he hc.cleared hd hT e
  have hv : v.Certified := hu.restrict hb hs d r ht hh he hc hf hd hp (by rintro _ rfl; exact hP) hj
  have hOrder : T.Ordered := ho.solve hb hs d r e hf hden hh he ht hc.cleared hd hT
  have hReg : T.Regular b.omitLast :=
    Surface.Regular.solve hb hs s ht hh he hc.cleared hd hT e b r hu hm hr
  obtain ⟨q⟩ := hi v T _ hv hOrder hReg
  have hx := address_movement hb hs r tendsto_id hm hu
  have hw : Walk B S hb hs u v id (A.plan t) := .solve u ht hh he hc.cleared hd hT
  refine ⟨q.prepend (hi:=strictMono_id) ht.plan_goes (root_slices ht) ht.nearby .rfl hp hx (hw.widths r) ?_⟩
  exact q.stop.root hk (q.nearby.eventually hed)

end Finishes
end View
end Hilbert16.Insertion
