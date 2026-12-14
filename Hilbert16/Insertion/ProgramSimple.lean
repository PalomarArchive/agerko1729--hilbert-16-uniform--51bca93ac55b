module

public import Hilbert16.Insertion.ProgramResult

@[expose] public section

/-! Solving a visible simple equation returns a fully recorded
coordinate change valid for all floors seeing the same field. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis}
  {L : HitFloor} {P : GraphLift X.graph (clock L)} (V : GraphSolution P A F)

theorem GraphSolution.width_visible {U : HitFloor}
    (hv : (U.pull P.inc.tendsto_atTop).Visible (F ∘ V.project ∘ (P.axis A).rest.atHit)) :
    (U.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth) := by
  refine hv.factor (Floor.moderate_const V.ε) ?_
  filter_upwards [(P.axis A).rest.hits.eventually V.same,ZeroGraph.anchor V.C V.equation] with i hi he
  have ht := hi.self_of_nhds
  change F (V.project _) = V.ε * P.liftWidth (ZeroGraph.embed V.C _) at ht
  rwa [he] at ht

namespace Vertex
variable (W : K.WidthRules)
include W

theorem simple (hf : F ∈ K.algebra X.chart) {g : X.box.Y → ℝ} (hl : X.box.Limits F g)
    (ho : A.Order g 1) (hn : ∀ᶠ i in atTop, X.chart.values F i ≠ 0)
    (hz : Tendsto F X.box.ranges (𝓝 0)) : Nonempty (X.Result F) := by
  let L : HitFloor := ⟨fun i => |X.chart.values F i|, hn.mono fun _ hi => abs_pos.mpr hi,
    by simpa only [abs_zero,Chart.values] using (hz.comp X.box.hits).abs⟩
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (X.chart.values F) L .rfl
  obtain ⟨V,hg,ht,hk⟩ := W.solution_full X.good hf P hz (ho.data hl).1 (A.vertical_limit hl 1) hε hs
  have hV := V.valid (W.tame X.graph X.good) (W.slope (.intro X.graph X.good hf) (Box.bounded_of_limit hz))
  refine ⟨of hg,V.change,⟨hV.1,fun U hu => ⟨hV.2 U hu,hk⟩⟩,?_,?_⟩
  · refine V.monomial.congr ?_
    exact (((P.axis A).rest.slice_limit _).eventually V.same).mono fun _ he => he.self_of_nhds.symm
  intro U hu
  have hw := V.width_visible (X := X) ((hu.pull P.inc.tendsto_atTop).congr
    (V.hit.mono fun _ hi => congrArg F hi.symm))
  exact (V.program W X.good hg ht {F} (.input rfl) hw).restrict (empty_subset _)

end Vertex
end Hilbert16.Insertion
