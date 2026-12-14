module

public import Hilbert16.Interior.BridgeConnector
public import Hilbert16.Interior.BridgeRules
public import Hilbert16.Interior.BridgeElimination
public import Hilbert16.Elimination

@[expose] public section

/-! # Transfer tests imply eliminability on the whole family of cyclic systems -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge

variable {P α : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {T : Set Atom} {d k : ℕ}

theorem written_rules {D : Fin k → Terminal P} (h : ∀ i, WrittenEntry T (D i).entry) (a : Choice k) :
    Written T (rules D d a) := by
  have hi := h a.1 _ (slots D d a.1) a.2.1
  dsimp only [rules]
  split
  · exact hi
  exact hi.flip

variable (A : Atlas d P α)

theorem written_system (h : ∀ i, WrittenEntry T (A.chart i).entry)
    (B : Connector.Transfer d) (w : A.prepared.Words) :
    Written T (Assembly.system (A.prepared.rules B w)) := by
  apply Written.system
  intro i
  unfold Assembly.Prepared.rules Assembly.zip
  split
  · exact written_connector _ _ _
  exact written_rules h _

theorem atlas_elimination (h : ∀ i, WrittenEntry T (A.chart i).entry) (ht : Tests T) :
    AtlasElimination d := by
  obtain ⟨B⟩ := Connector.transfer d
  exact ⟨P,α,inferInstance,inferInstance,inferInstance,A,B,
    fun w => (written_system A h B w).basic.eliminable ht⟩

end Hilbert16.Interior.Bridge

