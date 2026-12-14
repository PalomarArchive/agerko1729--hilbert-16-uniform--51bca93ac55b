module

public import Hilbert16.Assembly.Preparation

@[expose] public section

/-!
# The finite family and its uniform bound (§§13.9 and 14.7)

Given a prepared library, assemble one admissible system for
each alternating word of connector and interior labels. A
common bound on boundary pieces controls the number of words
and exceptional cycles. Hereditary finiteness of these systems
remains a separate premise.
-/

namespace Hilbert16.Assembly

open Dulac Set Function
noncomputable section

namespace Prepared

variable {d : ℕ} {P Z α β : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Fintype β] (D : Prepared d P Z α β) (A : Connector.Transfer d)

def family : Family where
  size := Fintype.card D.Words
  word i := word (D.rules A ((Fintype.equivFin D.Words).symm i)) D.param
  exceptions := D.m

theorem separates : (D.family A).Separates d :=
  Family.separates_of_mismatch _ fun _ _ _ _ _ => word_mismatch _ _ _ _

theorem covers : (D.family A).Covers d := by
  intro B E hB hE
  by_cases hn : B = 0
  · have he : inSquare B E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact Geometry.vertical_no_orbit (contDiff_field B E)
        (fun _ => by simp [field,Dulac.eval,hn]) C hC.1.1
    simp [he]
  let S := D.cells B E hB hE hn
  refine (encard_mono ?_).trans (S.passage_words (contDiff_field B E))
  rintro C ⟨hC,hnot⟩
  refine ⟨hC.1.1,hC.2,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨v,x,hx⟩ := D.from_word A hB hE hn hC hw
  apply hnot
  let j := Fintype.equivFin D.Words v
  have he : (D.family A).word j = word (D.rules A v) D.param := by
    unfold family
    dsimp only
    rw [show (Fintype.equivFin D.Words).symm j = v from (Fintype.equivFin D.Words).symm_apply_apply v]
  refine mem_iUnion_of_mem j ?_
  rw [he]
  exact ⟨hC,x,target_mem _ hx,hx⟩

theorem matching (hf : ∀ w : D.Words, (system (D.rules A w)).HF) : MatchingHypothesis d :=
  ⟨D.family A,D.covers A,D.separates A,fun _ => hf _⟩

end Prepared

/-- The two remaining tasks are construction of the prepared
interior rules and the all-coordinate finiteness statement for
their cyclic systems. -/
def PreparedSystems (d : ℕ) : Prop :=
  ∃ (P Z α β : Type)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : FiniteDimensional ℝ Z)
    (_ : Fintype β) (D : Prepared d P Z α β) (A : Connector.Transfer d),
      ∀ w : D.Words, (system (D.rules A w)).HF

theorem matching_of_prepared {d : ℕ} (h : PreparedSystems d) : MatchingHypothesis d := by
  obtain ⟨P,Z,α,β,hP,sP,fP,hZ,sZ,fZ,fβ,D,A,hf⟩ := h
  exact D.matching A hf

theorem theoremA_of_prepared (h : ∀ d : ℕ, 1 ≤ d → PreparedSystems d) : TheoremA :=
  theoremA_of_matching fun d hd => matching_of_prepared (h d hd)

end
end Hilbert16.Assembly
