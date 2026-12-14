module

public import Hilbert16.Flags.RegularSlope

@[expose] public section

/-! Inserting a width preserves each old scale exactly. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)

lemma StateGraph.scales_analytic : G.W.Analytic :=
  G.smooth.mono fun _ hx i => ((D.spec i.rev).1 _).comp hx

namespace GraphLift
variable {G} {w : ℕ → ℝ} (P : GraphLift G w)

theorem old_scale (i : Fin (D.n+1)) :
    G.W.Z i ∘ P.old = P.graph.W.Z (P.T.index i.rev).rev := by
  funext z
  change D.node i.rev (G.push (P.old z)) = P.E.node (P.T.index i.rev).rev.rev (P.push z)
  rw [Fin.rev_rev,← P.square,← P.R.exact_node]
  exact congrFun (P.T.exact_node i.rev) (P.push z)

theorem regular_pull : G.W.Pull P.graph.W P.old where
  ambient := Box.nearby_map P.goes (Eventually.of_forall fun _ => P.old.continuous.continuousAt)
  ordinary := P.graph.W.read_ordinary analyticAt_fst
  scales i := by
    rw [P.old_scale]
    exact Scales.forms_le_corrected (P.graph.W.scale_mem _)

theorem regular_state (h : G.Regular) : P.graph.W.AnalyticRead P.graph.state :=
  ((P.regular_pull.read G.scales_analytic P.graph.scales_analytic h.2).prod
    (P.graph.W.read_ordinary analyticAt_snd)).map P.T.add.fill.analyticAt

theorem pull_derivatives {f : B.Scalar} (hf : G.W.Derivatives f) : P.graph.W.Derivatives (f ∘ P.old) := by
  have ht := P.regular_pull.ambient.eventually hf.analytic
  refine ⟨ht.mono (fun _ hx => hx.comp (P.old.analyticAt _)),fun v => ?_⟩
  refine (P.regular_pull.regular G.scales_analytic P.graph.scales_analytic (hf.regular (P.old v))).congr ?_
  filter_upwards [ht] with x hx
  exact congrArg (fun d : P.box.X × P.box.Y →L[ℝ] ℝ => d v)
    (hx.differentiableAt.hasFDerivAt.comp x P.old.hasFDerivAt).fderiv.symm

theorem regular_width (h : G.Regular) : P.graph.W.Regular (P.T.width ∘ P.push) := by
  have hp : P.E.W.Pull P.graph.W P.push := by
    refine ⟨Box.nearby_map P.graph.goes (P.graph.smooth.mono fun _ h => h.continuousAt),P.regular_state h,?_⟩
    exact fun i => Scales.forms_le_corrected (P.graph.W.scale_mem i)
  exact hp.regular P.E.differential.analytic P.graph.scales_analytic
    (P.E.W.regular_exp (P.E.W.forms.neg_mem P.T.log_form))

end GraphLift
end Hilbert16.Insertion


