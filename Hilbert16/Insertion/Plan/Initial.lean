module

public import Hilbert16.Insertion.Plan.GraphRules
public import Hilbert16.Insertion.First.Reopening

@[expose] public section

/-! Initial elimination from differential closure, width insertion and ordinary parameters. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Interior.Bridge
open Elimination Box Insertion

theorem initial_of_graph_rules {R : Rings} (K : GraphRules) (d : K.Differential)
    (w : K.WidthRules) (a : K.Parameters)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  let J := GraphRules.withCore d w
  have D : J.Differential := GraphRules.withCore_differential d w
  have W : J.WidthRules := GraphRules.withCore_width d w
  have P : J.Parameters := GraphRules.withCore_parameters d w a
  have H := Vertex.reopening D W P (fun X => X.good.2)
  apply initial_of_programs J W (Vertex.feedback W P H)
  intro n z C
  obtain ⟨hg,hr⟩ := h C
  refine ⟨⟨hg,?_⟩,hr⟩
  exact Core.clm (ContinuousLinearMap.snd ℝ C.box.X C.box.Y) tendsto_snd

end Hilbert16.Interior.Bridge
