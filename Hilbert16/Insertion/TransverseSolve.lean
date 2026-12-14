module

public import Hilbert16.Insertion.SignedSolve
public import Hilbert16.Flags.GraphCenter

@[expose] public section

/-! Promoting the derivative coordinate in a higher-multiplicity call. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)

abbrev pivot (_C : A.Contacts F m) := Scales.jet F (m-1) A.dir

theorem read_pivot (i : ℕ) : pivot C (B.atHit i) = A.w F m i := by
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  rw [← he]
  exact congrFun (A.jets _) _

namespace GraphRules.WidthRules
variable {K : GraphRules} (W : K.WidthRules) {α : Type} {D : System α} {G : StateGraph D B}
  (hg : K.good G) (hf : F ∈ K.algebra G.chart)
include W hg hf

theorem promote {L : HitFloor} (hL : L.r =ᶠ[atTop] fun i => |A.w F m i|) :
    ∃ (P : GraphLift G (clock L)) (V : GraphSolution P A (pivot C)), K.good V.H ∧
      (K.records Conditioned.records).Valid G.chart V.H.chart V.change (pivot C) := by
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet G hg hf (m-1) A.dir
  have hl : L.r =ᶠ[atTop] fun i => |pivot C (B.atHit i)| := hL.mono fun i hi => hi.trans (congrArg abs (read_pivot C i).symm)
  obtain ⟨P,ε,hε,hs⟩ := G.select (pivot C ∘ B.atHit) L hl
  obtain ⟨V,hg',hk⟩ := W.solution hg hp P ht.base hc hd' hε hs
  have hv := V.valid (W.tame G hg) (W.slope (Signed.intro G hg hp) (Box.bounded_of_limit ht.base))
  exact ⟨P,V,hg',hv.1,fun U hu => ⟨hv.2 U hu,hk⟩⟩

end GraphRules.WidthRules

namespace GraphSolution
variable {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  (V : GraphSolution P A (pivot C))

theorem height_nz (z) : V.height z ≠ 0 := mul_ne_zero V.sign (Real.exp_ne_zero _)

theorem point : ∀ᶠ z in (P.axis A).rest.ranges, ∀ᶠ y in 𝓝 z,
    A.put (C.chart.restore (V.input y)) = V.project y := by
  have he : A.field (pivot C) = vertical (A.field F) (m-1) := A.jets _
  let Z := fun z => V.C.box.root (z,0)
  have ht : Tendsto Z (P.axis A).rest.ranges (𝓝 A.t) := V.C.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have ha : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
    filter_upwards [ZeroGraph.analytic V.C,(ZeroGraph.goes V.C).eventually P.smooth_width] with z h h'
    exact (P.lower A).continuous.continuousAt.prodMk (continuousAt_const.mul (h'.continuousAt.comp h.continuousAt))
  filter_upwards [V.large.eventually C.chart.large,ha,ht.eventually (Metric.ball_mem_nhds _ C.chart.pos),
    V.same,ZeroGraph.large V.C] with z hz ha ht heq hV
  have hu : ContinuousAt Z z := (V.C.box.analytic_root _ hV).continuousAt.comp
    (f := fun u => (u,0)) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ha.eventually (C.chart.box.openSet.eventually_mem hz),
    hu.eventually (Metric.isOpen_ball.eventually_mem ht),heq] with y hy hb heq
  have hh : vertical (A.field F) (m-1) (P.lower A y,Z y) = V.height y := by rw [← he]; exact heq
  exact congrArg A.put (C.chart.recover hy (Metric.ball_subset_closedBall hb) hh)

end GraphSolution
end Hilbert16.Insertion
