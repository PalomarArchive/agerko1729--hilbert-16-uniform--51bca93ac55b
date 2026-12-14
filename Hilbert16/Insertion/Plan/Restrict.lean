module

public import Hilbert16.Insertion.Plan.Near
public import Hilbert16.Insertion.OrderedSolve

@[expose] public section

/-! Restricting to a nearby graph adds one row which is omitted from the square Jacobian. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {v : View B S X L U} {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

namespace Surface
variable (s : v.Surface) (ht : A.RootGraph F t) {H : StateGraph X.system A.rest} (hh : K.good H)
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hf : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {T : (Vertex.of hh).fields}
    (hT : ∀ f ∈ T, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f)


variable (e : v.Equation F) (a : RowSplit s.E)
  (w : K.WidthRules) (hv : v.Certified)
  (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include w hv hm

set_option maxHeartbeats 800000 in
theorem Regular.solve (hr : s.Regular a) :
    (s.solve hb hs ht hh he hf hd hT e).Regular a.omitLast := by
  let x := v.p ∘ A.plan t ∘ A.rest.atHit
  have hx : Horizontal L x (v.p ∘ X.box.atHit) := movement hb hs w tendsto_id hm hv
  obtain ⟨j,hj,hi⟩ := hr.near hx
  have hl := hx.goes (v.goes.comp X.box.hits)
  have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
  refine ⟨j,hj,?_⟩
  filter_upwards [hi,hl.eventually s.core.analytic,hl.eventually hn] with i hi hu hv
  have heq : (s.solve hb hs ht hh he hf hd hT e).exactMatrix a.omitLast (x i) =
      s.exactMatrix a (x i) := by
    change v.W.original.prod (a.omitLast.keep.comp (fderiv ℝ (fun z => (s.F z,e.num z)) (x i))) = _
    rw [(hu.differentiableAt.hasFDerivAt.prodMk hv.differentiableAt.hasFDerivAt).fderiv]
    rfl
  rwa [← heq] at hi

end Surface
end View
end Hilbert16.Insertion
