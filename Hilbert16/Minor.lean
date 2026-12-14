module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The finite family of maximal minors

For Definition 3.7 and Theorem 3.16 we use ordered selections of
columns. Permutations may repeat a chart. The index set depends only
on the two spaces and is empty if there are more rows than columns.
-/

open Module Function Set

namespace Hilbert16

noncomputable section

abbrev MinorIndex (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Fin (finrank ℝ Y) ↪ Fin (finrank ℝ X)

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Embed the fixed basis of the row space into the chosen columns. -/
def columns (i : MinorIndex X Y) : Y →L[ℝ] X :=
  LinearMap.toContinuousLinearMap ((finBasis ℝ Y).constr ℝ (fun j => finBasis ℝ X (i j)))

@[simp] theorem columns_basis (i : MinorIndex X Y) (j : Fin (finrank ℝ Y)) :
    columns i (finBasis ℝ Y j) = finBasis ℝ X (i j) :=
  (finBasis ℝ Y).constr_basis ℝ _ j

/-- Full row rank implies invertibility on some fixed coordinate minor.
This includes the empty minor for a system with no equations. -/
theorem exists_columns_bijective {A : X →L[ℝ] Y} (hA : Surjective A) :
    ∃ i : MinorIndex X Y, Bijective (A.comp (columns i)) := by
  classical
  let b := finBasis ℝ X
  let c := finBasis ℝ Y
  have hs : ⊤ ≤ Submodule.span ℝ (range (A.toLinearMap ∘ b)) := by
    rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hA]
  let d := Basis.ofSpan hs
  let e := c.indexEquiv d
  have h (j : Fin (finrank ℝ Y)) : ∃ l, A (b l) = d (e j) :=
    Basis.ofSpan_subset hs (mem_range_self (e j))
  choose i hi using h
  have hinj : Injective i := by
    intro j k hjk
    apply e.injective
    apply d.injective
    rw [← hi j, ← hi k, hjk]
  let I : MinorIndex X Y := ⟨i, hinj⟩
  refine ⟨I, ?_⟩
  have he : (A.comp (columns I)).toLinearMap = (c.equiv d e).toLinearMap := by
    apply c.ext
    intro j
    change A (columns I (finBasis ℝ Y j)) = c.equiv d e (c j)
    rw [columns_basis, c.equiv_apply]
    exact hi j
  change Bijective (A.comp (columns I)).toLinearMap
  rw [he]
  exact (c.equiv d e).bijective

end

end Hilbert16
