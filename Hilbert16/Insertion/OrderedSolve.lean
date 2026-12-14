module

public import Hilbert16.Insertion.OrderedRegular
public import Hilbert16.Insertion.OrderedExtra

@[expose] public section

/-! Restriction to a regular zero records one further scalar equation
on the same independent space. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}

variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (d : K.Differential) (w' : K.WidthRules) (e : v.Equation F)
    (hf : F ∈ K.algebra X.chart) (he : e.den ∘ v.p ∈ K.algebra X.chart)

variable {H : StateGraph X.system A.rest} (hh : K.good H)
    (hp : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)

include hp in
theorem root_free : H.free = X.graph.free := by
  let p := ContinuousLinearMap.fst ℝ X.box.X A.E
  let a := H.free.toContinuousLinearMap.comp p
  let b := X.graph.free.toContinuousLinearMap.comp p
  have h : a =ᶠ[A.rest.nearby] b := hp.fun_comp Prod.fst
  obtain ⟨_,hu⟩ := (A.rest.hits.eventually (eventually_bind.mp h)).exists
  have he := EventuallyEq.fderiv_eq (𝕜 := ℝ) hu
  rw [a.fderiv,b.fderiv] at he
  exact ContinuousLinearEquiv.ext <| funext fun v => DFunLike.congr_fun he (v,0)

namespace Surface.Ordered
variable {s : v.Surface} (ho : s.Ordered)
    (ht : A.RootGraph F t) (hf' : Cleared (D := X.chart) (v.W.ring S) L v.p F)
    (hd : Cleared.Preserves (v.W.ring S) X.chart H.chart L L v.p (A.plan t))
    {M : (Vertex.of hh).fields}
    (hT : ∀ f ∈ M, Cleared (D := H.chart) (v.W.ring S) L (v.p ∘ A.plan t) f)
include ho d w' hf he

set_option maxHeartbeats 800000 in
theorem solve : (s.solve hb hs ht hh hp hf' hd hT e).Ordered := by
  intro N z hz
  let Y := Vertex.of hh
  let C := Split.of A
  let u := t ∘ Y.native.symm
  let q := Y.native ∘ z
  let V := v.restrict hb hs ht hh hp hf' hd hT
  let E := s.solve hb hs ht hh hp hf' hd hT e
  let p : Project v V (A.plan t) := ⟨.same v.W,ht.nearby,.rfl,hd⟩
  have hv := p.arrives ht.plan_goes hz
  obtain ⟨a,ha,hb',hr⟩ := e.regular hb hs d w' hf he ht hz.limit hv
  have hA : X.native.symm ∘ C.plan u = A.plan t ∘ Y.native.symm := by
    funext z
    refine Prod.ext ?_ rfl
    change X.graph.free.symm z.1 = H.free.symm z.1
    rw [root_free hp]
  have hq : Y.native.symm ∘ q =ᶠ[atTop] z := Eventually.of_forall fun i => Y.native.symm_apply_apply _
  have hx : C.plan u ∘ q =ᶠ[atTop] X.native ∘ A.plan t ∘ z := by
    filter_upwards [hq] with i hi
    apply X.native.symm.injective
    exact (congrFun hA _).trans ((congrArg (A.plan t) hi).trans (X.native.symm_apply_apply _).symm)
  have ht' := hr.pre (A := C) (C := C) (s := t) X.native.symm.toContinuousLinearMap Y.native.symm.toContinuousLinearMap hq hA
    (show X.native.symm (0,C.dir) = (0,C.dir) from Prod.ext (map_zero X.graph.free.symm) rfl)
  have he' : Implicit.NearEq atTop (C.plan u ∘ q) (v.p ∘ X.native.symm) (v.W.trace v.states) := by
    filter_upwards [hx,hv.limit.eventually (eventually_bind.mp v.states_eq)] with i hi hg
    rw [hi]
    have hj := X.native.symm.continuous.tendsto (X.native ((A.plan t ∘ z) i))
    rw [X.native.symm_apply_apply] at hj
    filter_upwards [hj.eventually hg] with r hr
    exact hr.symm.trans (congrArg _ (X.native.apply_symm_apply _))
  have hv' : N.Visible (v.W.factor a ∘ v.W.trace v.states ∘ C.plan u ∘ q) := by
    refine hb'.congr ?_
    filter_upwards [he',hx] with i he hx
    apply congrArg (v.W.factor a)
    change v.p _ = v.W.trace v.states ((C.plan u ∘ q) i)
    rw [← he.eq_of_nhds,hx]
    exact congrArg v.p (X.native.symm_apply_apply _).symm
  have head : v.W.Stack E.F N v.states (C.plan u ∘ q) :=
    ((ho hv).extend (G := E.F) (ContinuousLinearMap.fst ℝ s.E ℝ) rfl).germ (Eventually.of_forall fun _ => .rfl) hx.symm
  let a' := ContinuousLinearMap.snd ℝ s.E ℝ
  have hm : C.Regular q (v.W.row E.F a' a ∘ v.W.trace v.states) u :=
    ht'.congr (he'.mono fun _ h => h.fun_comp (e.num / v.W.factor a))
  have hs' := Workspace.Stack.solve C u v.states q head a' a ha hv' hm
  have hf' : v.states ∘ C.plan u = V.states := funext fun z => congrArg (Prod.snd ∘ v.p) (congrFun hA z)
  rw [hf'] at hs'
  exact hs'

end Surface.Ordered
end View

end Hilbert16.Insertion
