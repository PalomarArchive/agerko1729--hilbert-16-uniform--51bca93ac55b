module

public import Hilbert16.Insertion.ViewStart
public import Hilbert16.Insertion.ProgramCentre

@[expose] public section

/-! Reconstruct the remaining coordinates by the inverse affine
axis map. The old denominator must survive restriction. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
  {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
  (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)

def restrict (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f ∈ T, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f) :
    View B S (Vertex.of hh) L T where
  W := v.W
  p := v.p ∘ A.plan t
  c := v.c
  goes := v.goes.comp ht.plan_goes
  agree := EventuallyEq.trans (ht.nearby.eventually v.agree) he.symm
  trace := v.trace.root H.W ht hd (v.model hb hs) v.ordinary hf
  recover := ((ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap).comp v.recover
  offset := (A.e.symm (v.offset - A.origin)).1
  restored z := by
    let a := (ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap
    change a (v.recover (v.p (A.plan t z)).2) + a (v.offset - A.origin) = z.2
    rw [← map_add,← add_sub_assoc,v.restored]
    change a (A.origin + A.e (z.2,t z) - A.origin) = _
    rw [add_sub_cancel_left]
    exact congrArg Prod.fst (A.e.symm_apply_apply _)
  terms := hT

def root (hf : Calculated X.chart L U F)
    (hr : ReadsDivisors X.chart H.chart (A.plan t) id) :
    View B S (Vertex.of hh) L (pulled U (A.plan t)) := by
  have hd := hr.preserves (R := v.W.ring S) (L := L) (p := v.p) L.visible_r
  refine v.restrict hb hs ht hh he (v.clears hb hs hf) hd ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (v.terms _ hu).pull hr.nearby hd

def centre {m : ℕ} (T : X.Centre F A m) (hw : K.WidthRules)
    (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    {N : ℝ} (hm : ∀ᶠ i in atTop, |T.site.w i| ≤ N * L.r i) :
    View B S T.lower L {T.C.H} := by
  have h : K.Signed X.chart F := .intro X.graph X.good T.field
  have hd := Cleared.preserves_centre (p := v.p) (R := v.W.ring S) T.C hw X.good h hm T.agree
  have H := v.model hb hs
  refine v.restrict hb hs (A.root_contact T.C) T.good T.agree (H.jet hf (m-1) A.dir) hd ?_
  rintro _ rfl
  exact (H.centre T.C hw X.good h hm T.agree hf).2

end View
end Hilbert16.Insertion
