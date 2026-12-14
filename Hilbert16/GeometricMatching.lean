module

public import Hilbert16.Interior.SceneFinal
public import Hilbert16.Elimination

@[expose] public section

/-!
# The geometric matching families exist in every degree

The finite partition supplies a covering and separating
family without an analytic finiteness hypothesis. For a
degree with unbounded cycle counts every such atlas must
fail hereditary finiteness in at least one cyclic system.
-/

noncomputable section
open Function
namespace Hilbert16

structure PassageAtlas (d : ℕ) where
  space : Interior.FiniteSpace
  k : ℕ
  interior : Interior.Atlas d space.X (Fin k)
  connector : Connector.Transfer d

theorem passageAtlas_exists (d : ℕ) : Nonempty (PassageAtlas d) := by
  obtain ⟨P,k,⟨A⟩⟩ := Interior.finite_atlas d
  obtain ⟨B⟩ := Connector.transfer d
  exact ⟨P,k,A,B⟩

namespace PassageAtlas
variable {d : ℕ} (A : PassageAtlas d)
abbrev Words := A.interior.prepared.Words
def family := A.interior.prepared.family A.connector
def system (w : A.Words) := Assembly.system (A.interior.prepared.rules A.connector w)
def Hereditary := ∀ w, (A.system w).HF

theorem covers : A.family.Covers d := A.interior.prepared.covers A.connector
theorem separates : A.family.Separates d := A.interior.prepared.separates A.connector

theorem bound (h : A.Hereditary) : DegreeBound d A.family.Bstar :=
  A.family.degreeBound A.covers A.separates (fun _ => h _)

theorem bad_word (h : H d = ⊤) : ∃ w : A.Words, ¬(A.system w).HF := by
  by_contra! hn
  have ht := (finite_iff_degreeBound d).mpr ⟨_,A.bound hn⟩
  exact ht.ne h

theorem obstruction (h : H d = ⊤) :
    ∃ (w : A.Words) (P X Y : Type)
      (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : FiniteDimensional ℝ Y)
      (E : Datum P X Y) (z : ℕ → P × X),
      (A.system w).Derived E ∧ Injective z ∧ (∀ i, z i ∈ E.isolated) ∧
        ¬Continuation.HasElimination E.f z := by
  classical
  obtain ⟨w,hw⟩ := A.bad_word h
  unfold Datum.HF at hw
  push Not at hw
  obtain ⟨P,X,Y,_,_,_,_,_,_,_,_,_,E,hd,hi⟩ := hw
  let e := Set.Infinite.natEmbedding _ hi
  let z := fun i => (e i).val
  have hz : Injective z := Subtype.val_injective.comp e.injective
  have he : ∀ i, z i ∈ E.isolated := fun i => (e i).property
  refine ⟨w,P,X,Y,_,_,_,_,_,_,_,_,_,E,z,hd,hz,he,?_⟩
  rw [E.isolated_eq] at he
  rintro ⟨V,W,J,K,L,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,T,ht⟩
  exact T.impossible_of_elimination ht hz (fun i => (he i).2)

end PassageAtlas

def chosenAtlas (d : ℕ) : PassageAtlas d := (passageAtlas_exists d).some

theorem covering_separating_family (d : ℕ) : ∃ F : Family, F.Covers d ∧ F.Separates d :=
  ⟨(chosenAtlas d).family,(chosenAtlas d).covers,(chosenAtlas d).separates⟩

theorem theoremA_of_cyclic_finiteness (h : ∀ d : ℕ, 1 ≤ d → (chosenAtlas d).Hereditary) : TheoremA :=
  fun d hd => ⟨_,(chosenAtlas d).bound (h d hd)⟩

end Hilbert16
