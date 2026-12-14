module

public import Hilbert16.Insertion.ProgramPromote

@[expose] public section

/-! The unit-coefficient lifts retain the inverse bounds and a
program for the divided equation at each required floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) (U : K.Parameters)
include W U

set_option maxHeartbeats 850000 in
theorem active_scale {P : Parameter} {a : Exponent X.chart.n} (V : P.Solution X.graph a S.C)
    (hJ : K.good V.H) (hS : K.Section (P.graph X.graph) V.H V.Z)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ V.project ∈ K.algebra V.H.chart)
    {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun p => S.C.H p / baseWidth S.C X.graph a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c)) :
    Nonempty S.Scale := by
  let J := (P.axis A).rest
  have ha := W.tame X.graph X.good
  have hb := S.pivot_slope W
  have ht := V.bounded ha hb he
  have hh := V.hit_mass ha hb he
  have hu := V.small.comp J.hits
  have hn := V.normal W hJ hp S.field
  refine ⟨of hJ,V.calibrated,V.range,P.trial A,V.reference ha hb he hc,ht,hn.mem,V.compatible,?_,
    V.monomial,hu,⟨c,hc,hh⟩⟩
  intro L hL
  have hv : (L.pull P.inc.tendsto_atTop).Visible (V.H.chart.values V.width) := by
    rcases hL with hL|hL
    · have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^(2*m.factorial)) := by
        refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
        exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (V.positive _).ne')).symm
      exact hk.of_pow (by positivity) hu
    obtain ⟨g,_,hl⟩ := hn.differentiated.bounded ht
    have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^m) := by
      refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit (hl.values.comp J.hits)) ?_
      exact V.calibrated.atHits.mono fun _ h => h.trans (mul_comm _ _)
    exact hk.of_pow (by have := S.C.order; omega) hu
  exact ⟨⟨V.conditioned ha hb hv,V.pull W hJ hp⟩,V.program_rescale U X.good hJ hS S.field hv⟩

theorem unit (T : S.H.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    (h : Nonempty (Axis.immediate T hc).BoundedLift) : Nonempty S.Scale := by
  let I := Axis.immediate T hc
  let a := Scales.fraction T.order (2*m.factorial)
  have ha : 0 < a := Scales.fraction_pos I.strict (by positivity)
  have hw : I.width =ᶠ[A.rest.ranges] baseWidth S.C X.graph a := StateGraph.aligned S.C S.agree a
  have ht : Tendsto (fun p => S.C.H p / baseWidth S.C X.graph a p ^ (2*m.factorial))
      A.rest.ranges (𝓝 I.limit) := by
    refine I.converges.congr' ?_
    filter_upwards [hw] with z hz
    exact (I.identity z).symm.trans (congrArg (fun r => S.C.H z / r ^ (2*m.factorial)) hz)
  obtain ⟨V⟩ := h
  have hl : Tendsto (fun i => A.w F m (V.φ i) / baseWidth S.C X.graph a (A.rest.atHit (V.φ i))) atTop (𝓝 V.u) := by
    refine V.lim.congr' ?_
    filter_upwards [(A.rest.hits.comp V.inc.tendsto_atTop).eventually hw] with i hi
    exact congrArg (A.w F m (V.φ i) / ·) hi
  obtain ⟨P,hP⟩ := selectParameter S.C (W.tame X.graph X.good) (S.pivot_slope W) ha V.inc hl
  obtain ⟨J,hJ,hS,hp⟩ := P.solve_full X.graph a S.C W U X.good S.field ha hP
  exact S.active_scale W U J hJ hS hp I.positive ht

end Hilbert16.Insertion.Vertex.Centre
