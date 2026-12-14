module

public import Hilbert16.Flags.SignedTree

@[expose] public section

/-!
# Injectivity of the expansion map

For a fixed ordinary slice, functions represented by certified
holomorphic transfer trees form a ring of local germs. Its
canonical expansion is an injective ring homomorphism.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (S : C.SliceMap Y) {D E : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}

omit [IsScalarTower ℝ ℂ Y] in
theorem constant (c : ℝ) : S.Represents (Tree.atom le_rfl 0 (fun _ => (c:ℂ))) (fun _ => c) :=
  (S.scalar 0 c).congr (Eventually.of_forall fun _ => by simp)

def functions : Subring (Germ C.box.nearby ℝ) where
  carrier := {v | ∃ D g, S.Represents D g ∧ (g : Germ C.box.nearby ℝ) = v}
  zero_mem' := ⟨_,_,S.constant 0,rfl⟩
  one_mem' := ⟨_,_,S.constant 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨_,_,h.add k,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨_,_,h,rfl⟩ ⟨_,_,k,rfl⟩
    exact ⟨_,_,h.mul k,rfl⟩
  neg_mem' := by rintro _ ⟨_,_,h,rfl⟩; exact ⟨_,_,h.neg,rfl⟩

abbrev Coefficients (C : Flagged x) := Series (C.n+1) (AnalyticGerm ℝ ℂ C.box.b)

def Represents.germ {S : C.SliceMap Y} (h : S.Represents D g) : S.functions := ⟨g,⟨D,g,h,rfl⟩⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma exists_germ (v : S.functions) : ∃ D g, ∃ h : S.Represents D g, h.germ = v := by
  obtain ⟨D,g,h,he⟩ := v.2
  exact ⟨D,g,h,Subtype.ext he⟩

lemma exists_unique_series (v : S.functions) :
    ∃! a : Coefficients C, ∃ D g, ∃ h : S.Represents D g, h.germ = v ∧ h.series = a := by
  obtain ⟨D,g,h,rfl⟩ := S.exists_germ v
  refine ⟨h.series,⟨D,g,h,rfl,rfl⟩,?_⟩
  rintro _ ⟨_,_,h',he,rfl⟩
  exact (h'.series_eq h).mpr (Germ.coe_eq.mp (congrArg Subtype.val he))

def array (v : S.functions) : Coefficients C := (S.exists_unique_series v).choose

lemma Represents.array_germ {S : C.SliceMap Y} (h : S.Represents D g) : S.array h.germ = h.series :=
  ((S.exists_unique_series h.germ).choose_spec.2 _ ⟨D,g,h,rfl,rfl⟩).symm

def expansionMap : S.functions →+* Coefficients C where
  toFun := S.array
  map_zero' := by
    change S.array (S.constant 0).germ = 0
    rw [(S.constant 0).array_germ,(S.constant 0).zero_iff]
    rfl
  map_one' := by
    change S.array (S.constant 1).germ = 1
    rw [(S.constant 1).array_germ,(S.constant 1).series_congr (S.scalar 0 1),S.series_scalar]
    exact Series.single_zero_one
  map_add' a b := by
    obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
    obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
    change S.array (h.add k).germ = S.array h.germ + S.array k.germ
    rw [(h.add k).array_germ,h.array_germ,k.array_germ,h.series_add]
  map_mul' a b := by
    obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
    obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
    change S.array (h.mul k).germ = S.array h.germ * S.array k.germ
    rw [(h.mul k).array_germ,h.array_germ,k.array_germ,h.series_mul]

theorem expansion_injective : Injective S.expansionMap := by
  intro a b he
  obtain ⟨_,_,h,rfl⟩ := S.exists_germ a
  obtain ⟨_,_,k,rfl⟩ := S.exists_germ b
  change S.array h.germ = S.array k.germ at he
  rw [h.array_germ,k.array_germ,h.series_eq k] at he
  exact Subtype.ext (Germ.coe_eq.mpr he)

theorem series_of {D} (h : S.Represents D g) : S.expansionMap h.germ = h.series := h.array_germ

theorem detect (h : (g : Germ C.box.nearby ℝ) ∈ S.functions) :
    C.box.Identical g ∨ Nonempty (C.weights.First g) := by
  obtain ⟨_,_,h,he⟩ := h
  have hg := h.congr (Germ.coe_eq.mp he)
  rcases hg.reading.choose_spec.nearby_or_first hg.value with he|he
  · exact Or.inl (Box.identical_of_nearby he)
  exact Or.inr he

end Hilbert16.Elimination.Flagged.SliceMap
