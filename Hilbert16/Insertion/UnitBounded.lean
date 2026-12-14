module

public import Hilbert16.Insertion.UnitCentre
public import Hilbert16.Insertion.ParameterSelect
public import Hilbert16.Insertion.ParameterRescaling

@[expose] public section

/-! The bounded branch at a regular first coefficient of the centre mass. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W U

set_option maxHeartbeats 700000 in
theorem unit_bounded (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Nonempty (Axis.immediate T hc).BoundedLift) :
    Nonempty ((K.language Conditioned.records).Rescaling S) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hH hh he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    let I := Axis.immediate T hc
    let a := Scales.fraction T.order (2*m.factorial)
    have ha : 0 < a := Scales.fraction_pos I.strict (by positivity)
    have hw : I.width =ᶠ[A.rest.ranges] baseWidth C G a := StateGraph.aligned C he a
    have ht : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial))
        A.rest.ranges (𝓝 I.limit) := by
      refine I.converges.congr' ?_
      filter_upwards [hw] with z hz
      exact (I.identity z).symm.trans (congrArg (fun r => C.H z / r ^ (2*m.factorial)) hz)
    obtain ⟨V⟩ := h
    have hlim : Tendsto (fun i => A.w F m (V.φ i) / baseWidth C G a (A.rest.atHit (V.φ i))) atTop (𝓝 V.u) := by
      refine V.lim.congr' ?_
      filter_upwards [(A.rest.hits.comp V.inc.tendsto_atTop).eventually hw] with i hi
      exact congrArg (A.w F m (V.φ i) / ·) hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    obtain ⟨P,hP⟩ := selectParameter C (W.tame G hg) hb ha V.inc hlim
    obtain ⟨J,hJ,hp⟩ := P.solve G a C W U hg hf ha hP
    exact Parameter.Solution.rescaling (S := S) J W hg hf hJ hp I.positive ht

end Hilbert16.Insertion.GraphRules.WidthRules
