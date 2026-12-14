module

public import Hilbert16.Interior.SectorSupply
public import Hilbert16.Insertion.Plan.Initial

@[expose] public section

/-! The graph-algebra obligations suffice for the uniform limit-cycle bound. -/

noncomputable section
namespace Hilbert16.Interior.Bridge
open Elimination Insertion

theorem theoremA_of_graph_rules (K : GraphRules) (d : K.Differential)
    (w : K.WidthRules) (a : K.Parameters)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      mobileRings.ring C ≤ K.algebra (baseGraph C).chart) : TheoremA :=
  theoremA_of_initial_elimination (initial_of_graph_rules K d w a h)

end Hilbert16.Interior.Bridge
