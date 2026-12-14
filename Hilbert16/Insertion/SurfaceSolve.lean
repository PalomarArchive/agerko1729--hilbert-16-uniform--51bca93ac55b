module

public import Hilbert16.Insertion.SurfaceRow
public import Hilbert16.Insertion.SurfaceSlot

@[expose] public section

/-! A graph solve adjoins its numerator, increasing the number
of independent equations by one. -/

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

def solve (e : v.Equation F) : (v.restrict hb hs ht hh he hf hd hT).Surface where
  E := s.E × ℝ
  dim := by
    change Module.finrank ℝ v.W.Ord = Module.finrank ℝ A.E + Module.finrank ℝ (s.E × ℝ)
    have ha := A.e.toLinearEquiv.finrank_eq
    rw [s.dim,← ha,Module.finrank_prod,Module.finrank_prod]
    omega
  F z := (s.F z,e.num z)
  raw a := by
    let u := a.comp (ContinuousLinearMap.inl ℝ s.E ℝ)
    have hu : (fun z => a (s.F z,e.num z)) = (u ∘ s.F) + e.num * (fun _ => a (0,1)) := by
      funext z
      have hv : (s.F z,e.num z) = (s.F z,0) + e.num z • (0,(1:ℝ)) := by simp
      rw [hv,map_add,map_smul]; rfl
    change (fun z => a (s.F z,e.num z)) ∈ v.W.ring S
    rw [hu]; exact (v.W.ring S).add_mem (s.raw u) ((v.W.ring S).mul_mem e.nh (RawTerm.const _))
  core := s.core.pair (RawTerm.core e.nh (v.W.core hb hs v.c))
  zero := by
    filter_upwards [ht.nearby.eventually s.zero,ht.nearby.eventually e.eq,ht.zero] with z hz hu hf
    refine Prod.ext hz ?_
    exact hu.trans (by change F (A.plan t z) * _ = 0; rw [show F _ = 0 from hf,zero_mul])
  J z := s.supplement e A (A.plan t z)
  tangent := by
    have hn := (RawTerm.core e.nh (v.W.core hb hs v.c)).analytic
    have hg := v.goes.comp ht.plan_goes
    filter_upwards [ht.plan_goes.eventually (s.supplement_spec hb hs e ht),hg.eventually hn,
      hg.eventually s.core.analytic,ht.zero.filter_mono A.rest.ranges_le_nearby] with z hr ha hb hz r
    obtain ⟨hc,hm,hk⟩ := hr hz r
    refine ⟨hc,?_⟩
    change fderiv ℝ (fun q => (s.F q,e.num q)) ((v.p ∘ A.plan t) z) (0,s.supplement e A (A.plan t z) r) = r
    rw [(hb.differentiableAt.hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt).fderiv]
    exact Prod.ext hm hk
  cleared a r := (s.supplement_cleared hb hs e ht a r).pull ht.nearby hd

end Surface

end View
end Hilbert16.Insertion
