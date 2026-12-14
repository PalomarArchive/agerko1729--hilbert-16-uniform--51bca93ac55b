module

public import Hilbert16.Insertion.TargetWidth
public import Hilbert16.Insertion.ZeroGraph

@[expose] public section

/-! Projection of the regular width graph to the calling chart. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L)) (A : B.Axis) (F : B.Scalar)

structure GraphSolution where
  ε : ℝ
  sign : ε ≠ 0
  equation : ∀ᶠ i in atTop, P.variableTarget F ε (P.box.atHit i) = 0
  C : (P.axis A).Simple (P.variableTarget F ε)
  H : StateGraph P.E (P.axis A).rest
  c : H.c = P.graph.c
  free : H.free = P.graph.free
  nearby : ∀ᶠ z in (P.axis A).rest.ranges, H.push =ᶠ[𝓝 z] P.graph.push ∘ ZeroGraph.embed C

theorem GraphLift.solution (hg : G.Tame) {g : B.Y → ℝ} (hl : B.Limits F g) (ho : A.Order g 1)
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) : Nonempty (GraphSolution P A F) := by
  have hz := (ho.data hl).2 0 one_pos
  rw [vertical_zero] at hz
  obtain ⟨C⟩ := P.regular_target A hg ε (ho.data hl).1 hl.analytic (A.vertical_limit hl 1) hz
  obtain ⟨H,hc,he,hh⟩ := ZeroGraph.lower C P.graph
  refine ⟨ε,hε,?_,C,H,hc,he,hh⟩
  filter_upwards [P.insert.hit,hv] with i hi he
  exact sub_eq_zero.mpr ((congrArg F hi.1).trans (he.trans (congrArg (ε * ·) hi.2.symm)))

namespace GraphSolution
variable {P A F} (V : GraphSolution P A F)

abbrev embed := ZeroGraph.embed V.C
def project := P.old ∘ V.embed
def height := fun z => V.ε * P.liftWidth (V.embed z)

theorem same : ∀ᶠ z in (P.axis A).rest.ranges, F ∘ V.project =ᶠ[𝓝 z] V.height :=
  (ZeroGraph.vanishes V.C).mono fun _ hz => hz.mono fun _ hh => sub_eq_zero.mp hh

theorem hit : ∀ᶠ i in atTop, V.project ((P.axis A).rest.atHit i) = B.atHit (P.σ i) :=
  (ZeroGraph.anchor V.C V.equation).mono fun i h => (congrArg P.old h).trans (P.hit i)

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 ((P.axis A).rest.atHit i),
    V.project z = V.project ((P.axis A).rest.atHit i) → z = (P.axis A).rest.atHit i := by
  let J := (P.axis A).rest
  filter_upwards [P.unique,J.hits.eventually (ZeroGraph.analytic V.C),J.hits.eventually V.same,
    ZeroGraph.anchor V.C V.equation] with i hi hc hv ha
  rw [← ha] at hi
  filter_upwards [hc.continuousAt.eventually hi,hv] with z hh hz he
  have hw := hz.symm.trans ((congrArg F he).trans hv.self_of_nhds)
  exact ZeroGraph.injective V.C (hh he (mul_left_cancel₀ V.sign hw))

def change : B.Change (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  dim := P.rest_dim A
  map := V.project
  hit := V.hit
  cont := ((P.axis A).rest.hits.eventually (ZeroGraph.analytic V.C)).mono fun _ h =>
    P.old.continuous.continuousAt.comp h.continuousAt
  unique := V.unique
  fixed := Eventually.of_forall fun z => P.fixed z.1
  ordinary := tendsto_snd.comp ((P.goes.comp (ZeroGraph.goes V.C)).comp ((P.axis A).rest.slice_limit _))

set_option maxHeartbeats 750000 in
theorem compatible : G.chart.Compatible V.H.chart V.change :=
  by
    intro a
    have ht := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull (P.pull_old a)
    exact ht

theorem monomial : V.H.chart.Monomial V.height := by
  have he : V.H.chart.box.Stable (fun _ => V.ε) := ⟨_,V.sign,tendsto_const_nhds⟩
  have hw := (ZeroGraph.compatible V.C V.equation P.graph V.H V.nearby).pull P.insert.mono
  exact (Chart.monomial_of_stable he).mul hw

end GraphSolution
end Hilbert16.Insertion
