module

public import Hilbert16.Insertion.Certificate.TraceRoot
public import Hilbert16.Insertion.Certificate.View
public import Hilbert16.Insertion.ViewRoot

@[expose] public section

/-! # Signed denominators at a regular root or derivative centre -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v} (h : v.Certified) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f∈S,Core B.box.ranges f)
    (d : K.Differential) (w : K.WidthRules)
    {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
include h hb hs d w

theorem restrict (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F)
    (hf' : F∈K.algebra X.chart)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    (hp : ∀ u ∈ K.algebra X.chart,u ∘ A.plan t ∈ K.algebra H.chart)
    {T : (Vertex.of hh).fields} (ha : (Vertex.of hh).available T)
    (hT : ∀ f ∈ T, Insertion.Certified (D:=H.chart) K (v.W.ring S) L (v.p ∘ A.plan t) f) :
    (v.restrict hb hs ht hh he hf.cleared hd (T:=T) (fun _ hu => (hT _ hu).cleared)).Certified :=
  ⟨ha,hT,h.trace.root (A:=A) (D:=X.chart) (n:=H.chart.n) (U:=L) H.W d w ht hd hp (v.certified_model hb hs h) hf (.intro X.graph X.good hf')⟩

theorem root (hf : Calculated X.chart L U F)
    (hr : ReadsDivisors X.chart H.chart (A.plan t) id)
    (hp : ∀ u ∈ K.algebra X.chart,u ∘ A.plan t ∈ K.algebra H.chart) :
    (v.root hb hs ht hh he hf hr).Certified := by
  have hd := hr.preserves (R:=v.W.ring S) (L:=L) (p:=v.p) L.visible_r
  refine h.restrict hb hs d w ht hh he (v.certificate hb hs d w h hf) (v.certified_signed d w h hf).mem hd hp
    (T:=pulled U (A.plan t)) ?_ ?_
  · rintro _ ⟨f,hf,rfl⟩
    exact hp f (h.available f hf)
  rintro _ ⟨f,hf,rfl⟩
  exact (h.terms f hf).pull hr.nearby hd hp

theorem centre {m : ℕ} (T : X.Centre F A m)
    (hf : Insertion.Certified (D:=X.chart) K (v.W.ring S) L v.p F)
    {N : ℝ} (hm : ∀ᶠ i in atTop,|T.site.w i| ≤ N * L.r i) :
    (v.centre hb hs T w hf.cleared hm).Certified := by
  have hF : K.Signed X.chart F := .intro X.graph X.good T.field
  have hd := Cleared.preserves_centre (p:=v.p) (R:=v.W.ring S) T.C w X.good hF hm T.agree
  have H := v.certified_model hb hs h
  refine h.restrict hb hs d w (A.root_contact T.C) T.good T.agree (H.jet hf (m-1) A.dir)
    (GraphRules.Signed.pivot T.C hF).mem hd T.pull (T:={T.C.H}) ?_ ?_
  · rintro _ rfl; exact T.mass
  rintro _ rfl
  rw [← GraphRules.preMass_eq (B:=X.chart) T.C]
  exact (H.mass hf T.C).pull (A.root_contact T.C).nearby hd T.pull

end Certified
end View
end Hilbert16.Insertion
