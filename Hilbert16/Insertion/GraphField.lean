module

public import Hilbert16.Insertion.GraphLift

@[expose] public section

/-! The new chart remains an ordinary graph over a total layout. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Flags Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {w : ℕ → ℝ} (P : GraphLift G w)

theorem target : Tendsto P.state P.box.ranges (𝓝 P.E.box.b) := by
  have ht : Tendsto P.state P.box.ranges (𝓝 (P.T.add.fill (G.c,P.box.b.2))) :=
    (P.T.add.fill.continuous.tendsto _).comp
      ((G.target.comp P.goes).prodMk_nhds ((continuous_snd.tendsto _).comp tendsto_snd))
  have he : P.state ∘ P.box.atHit = P.E.box.y := funext fun i => congrArg Prod.snd (P.at_state i)
  have hu := ht.comp P.box.hits
  rw [he] at hu
  rwa [tendsto_nhds_unique hu P.E.box.hy] at ht

def graph : StateGraph P.E P.box where
  seeds := (fun f => f ∘ P.old) '' G.seeds
  total := P.T.total P.R.total
  free := ContinuousLinearEquiv.refl ℝ _
  state := P.state
  c := P.E.box.b
  inputs := tendsto_id
  target := P.target
  analytic := by
    filter_upwards [P.goes.eventually G.analytic] with q h
    exact (P.T.add.fill.analyticAt _).comp ((h.comp (P.old.analyticAt q)).prod (analyticAt_snd.comp analyticAt_snd))
  bounded y := by
    obtain ⟨K,hK,hb⟩ := G.bounded y.1
    let U := Metric.closedBall y.2 1
    have hu : ∀ᶠ z in P.box.free ×ˢ 𝓝 y, z.2.2 ∈ U :=
      ((continuous_snd.tendsto _).comp tendsto_snd) (Metric.closedBall_mem_nhds _ one_pos)
    refine ⟨P.T.add.fill '' (K ×ˢ U),(hK.prod (isCompact_closedBall _ _)).image P.T.add.fill.continuous,?_⟩
    filter_upwards [(P.approach y).eventually hb,hu] with p hp hq
    exact ⟨_,⟨hp,hq⟩,rfl⟩

theorem pull_mono {F : P.E.chart.Scalar} (h : P.E.chart.Monomial F) :
    P.graph.chart.Monomial (F ∘ P.push) := by
  obtain ⟨a,c,hc,ht⟩ := h
  let u := fun q : ℕ × P.box.Y => (q.1,P.state (P.box.slice q))
  have hv : Tendsto u P.box.slices P.E.box.slices :=
    tendsto_fst.prodMk (P.target.comp (P.box.slice_limit P.box.b))
  refine ⟨a,c,hc,(ht.comp hv).congr' (Eventually.of_forall fun q => ?_)⟩
  let z := P.box.slice q
  exact congrArg (F (P.push z) / ·) (congrFun (P.graph.mono a).symm z)

theorem pull_old (a : Exponent (D.n+1)) : P.graph.chart.Monomial (G.W.monomial a ∘ P.old) := by
  have h := P.pull_mono (P.T.old_monomial a)
  have he : (P.R.shifted.W.monomial a ∘ P.T.old) ∘ P.push = G.W.monomial a ∘ P.old := by
    funext z
    rw [P.R.mono,G.mono]
    exact congrArg (D.W.monomial a) (P.square z)
  rwa [he] at h

end Hilbert16.Insertion.GraphLift
