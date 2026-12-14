module

public import Hilbert16.Elimination.Application
public import Hilbert16.Interior.Atlas

@[expose] public section

/-!
# Conditional reduction via exact elimination

The atlas must cover the polynomial vector fields of the given
degree. The analytic hypothesis concerns the enlarged equations
on saturated flags and closure of their calculus under leading
normalization, centre restriction and visible rescaling.
-/

noncomputable section
namespace Hilbert16

def AtlasElimination (d : ℕ) : Prop :=
  ∃ (P α : Type)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (A : Interior.Atlas d P α) (B : Connector.Transfer d),
      ∀ w : A.prepared.Words, Continuation.Eliminable (Assembly.system (A.prepared.rules B w))

theorem AtlasElimination.systems {d : ℕ} (h : AtlasElimination d) : Assembly.PreparedSystems d := by
  obtain ⟨P,α,_,_,_,A,B,h⟩ := h
  exact A.systems B (fun w => Continuation.Eliminable.hereditary (h w))

theorem theoremA_of_elimination (h : ∀ d : ℕ, 1 ≤ d → AtlasElimination d) : TheoremA :=
  Assembly.theoremA_of_prepared fun d hd => (h d hd).systems

end Hilbert16
