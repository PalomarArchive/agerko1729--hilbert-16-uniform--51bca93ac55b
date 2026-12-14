module

public import Hilbert16.Assembly
public import Hilbert16.Continuation.Reduction

@[expose] public section

/-!
# The remaining inputs to §14.7

Both construction of the rule library and the test construction
are hypotheses of the result below.
-/

noncomputable section
namespace Hilbert16

def PreparedTests (d : ℕ) : Prop :=
  ∃ (P Z α β : Type)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : FiniteDimensional ℝ Z)
    (_ : Fintype β) (D : Assembly.Prepared d P Z α β) (A : Connector.Transfer d),
      ∀ w : D.Words, Continuation.SequenceTests (Assembly.system (D.rules A w))

theorem PreparedTests.systems {d : ℕ} (h : PreparedTests d) : Assembly.PreparedSystems d := by
  obtain ⟨P,Z,α,β,hP,sP,fP,hZ,sZ,fZ,fβ,D,A,ht⟩ := h
  exact ⟨P,Z,α,β,hP,sP,fP,hZ,sZ,fZ,fβ,D,A,fun w => Continuation.hereditary (ht w)⟩

theorem theoremA_of_prepared_tests (h : ∀ d : ℕ, 1 ≤ d → PreparedTests d) : TheoremA :=
  Assembly.theoremA_of_prepared fun d hd => (h d hd).systems

end Hilbert16
