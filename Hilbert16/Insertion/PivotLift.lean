module

public import Hilbert16.Insertion.TransverseSolve

@[expose] public section

/-! Calibration of the promoted pivot on the calling chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  (V : GraphSolution P A (pivot C))

theorem input_hit : ∀ᶠ i in atTop,
    V.input ((P.axis A).rest.atHit i) = (A.rest.atHit (P.σ i),A.w F m (P.σ i)) := by
  filter_upwards [V.hit,(P.axis A).rest.hits.eventually V.same] with i hi hv
  let z := (P.axis A).rest.atHit i
  have he : A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) = B.atHit (P.σ i) := Prod.ext rfl (A.read_coords _)
  have he' : A.put (P.lower A z,V.C.box.root (z,0)) = A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) :=
    hi.trans he.symm
  have hx := congrArg Prod.fst (A.injective he')
  exact Prod.ext hx (hv.self_of_nhds.symm.trans ((congrArg (pivot C) hi).trans (read_pivot C _)))

def calibrated : Axis.Calibrated C (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  forward := V.input
  width := V.height
  hit := input_hit C V
  continuous := by
    have hh : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
      filter_upwards [ZeroGraph.analytic V.C,(ZeroGraph.goes V.C).eventually P.smooth_width] with z h h'
      exact (P.lower A).continuous.continuousAt.prodMk (continuousAt_const.mul (h'.continuousAt.comp h.continuousAt))
    exact (P.axis A).rest.hits.eventually hh
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => height_nz C V z
  unique := by
    filter_upwards [V.unique,(P.axis A).rest.hits.eventually (point C V)] with i hi he
    filter_upwards [hi,he] with z hz hj hv
    exact hz (hj.symm.trans ((congrArg (A.put ∘ C.chart.restore) hv).trans he.self_of_nhds))

theorem range : (calibrated C V).Range where
  dim := P.rest_dim A
  fixed := Eventually.of_forall fun z => P.fixed z.1
  param := tendsto_snd.comp (tendsto_fst.comp (V.large.comp ((P.axis A).rest.slice_limit _)))
  height := tendsto_snd.comp (V.large.comp ((P.axis A).rest.slice_limit _))

theorem same_change : (range C V).change.map =ᶠ[(P.axis A).rest.nearby] V.change.map :=
  eventually_bind.mpr (point C V)

theorem transverse : Tendsto (fun q => ((calibrated C V).inputs q).2 /
    (calibrated C V).width ((P.axis A).rest.slice q)) (P.axis A).rest.slices (𝓝 1) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (div_self (height_nz C V _)).symm)

end Hilbert16.Insertion.GraphSolution
