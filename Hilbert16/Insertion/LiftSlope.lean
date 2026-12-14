module

public import Hilbert16.Insertion.LiftAxis
public import Hilbert16.Insertion.WidthLimits
public import Hilbert16.Insertion.BoundedSlope

@[expose] public section

/-! Derivative bounds on the solved graph after an insertion. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}

def StateGraph.Tame (G : StateGraph D B) := BoundedSlope B.ranges G.state

theorem StateGraph.initial_tame (D : System α) (h : D.Total) : (StateGraph.initial D h).Tame :=
  BoundedSlope.linear (ContinuousLinearMap.snd ℝ D.box.X D.box.Y)

theorem StateGraph.Tame.push (hg : G.Tame) : BoundedSlope B.ranges G.push :=
  (BoundedSlope.linear (G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y))).pair hg

namespace GraphLift
variable {w : ℕ → ℝ} (P : GraphLift G w)

theorem tame (hg : G.Tame) : P.graph.Tame := by
  have h := BoundedSlope.comp hg (BoundedSlope.linear P.old) P.goes
  let J : (P.box.X × P.box.Y) →L[ℝ] P.T.add.Extra :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  exact (h.pair (BoundedSlope.linear J)).map P.T.add.fill

theorem smooth_width : ∀ᶠ z in P.box.ranges, AnalyticAt ℝ (P.T.width ∘ P.push) z :=
  P.graph.smooth.mono fun _ hz => (((P.T.add.log_spec P.E.M.valid).1 _).neg.rexp).comp hz

theorem width_small (hw : Tendsto w atTop atTop) : Tendsto (P.T.width ∘ P.push) P.box.ranges (𝓝 0) :=
  (P.T.zero (hw.comp P.R.inc.tendsto_atTop) _).comp P.graph.goes

theorem slope (hg : G.Tame) (hw : Tendsto w atTop atTop) :
    Tendsto (fderiv ℝ (P.T.width ∘ P.push)) P.box.ranges (𝓝 0) :=
  (P.tame hg).push.vanish P.graph.goes
    (Eventually.of_forall fun z => ((P.T.add.log_spec P.E.M.valid).1 z).neg.rexp.differentiableAt)
    (P.T.small_derivative (hw.comp P.R.inc.tendsto_atTop) _)

end GraphLift
end Hilbert16.Insertion
