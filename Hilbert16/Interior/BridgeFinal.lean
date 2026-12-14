module

public import Hilbert16.Interior.BridgeAtlas
public import Hilbert16.Interior.SceneFinal

@[expose] public section

/-! # Reduction to elimination for independent transfer arguments -/

noncomputable section
open Set
namespace Hilbert16.Interior.Bridge

theorem written_atlas (d : ℕ) {T : Set Atom} (hT : Supply T) :
    ∃ P : FiniteSpace, ∃ k : ℕ, ∃ A : Atlas d P.X (Fin k), ∀ i, WrittenEntry T (A.chart i).entry := by
  obtain ⟨P,A,h⟩ := Scene.written_partition (d := d) (fun U => Scene.complete U T hT)
  exact ⟨P,A.count,A.atlas,h⟩

theorem transfer_atlas (d : ℕ) :
    ∃ P : FiniteSpace, ∃ k : ℕ, ∃ A : Atlas d P.X (Fin k), ∀ i, WrittenEntry transfers (A.chart i).entry :=
  written_atlas d supply_transfers

theorem elimination (d : ℕ) {T : Set Atom} (hT : Supply T) (ht : Tests T) : AtlasElimination d := by
  obtain ⟨P,k,A,hA⟩ := written_atlas d hT
  exact atlas_elimination A hA ht

theorem theoremA_of_tests {T : Set Atom} (hT : Supply T) (ht : Tests T) : TheoremA :=
  theoremA_of_elimination fun d _ => elimination d hT ht

end Hilbert16.Interior.Bridge

