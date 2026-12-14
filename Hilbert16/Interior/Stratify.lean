module

public import Hilbert16.Interior.Cuts

@[expose] public section

/-! # Stratification from a finite exceptional parameter set (§12.34) -/

namespace Hilbert16.Geometry

open Dulac Filter Set
open scoped Topology
noncomputable section

variable {V : Plane → Plane} {s : Set Plane} {n m : ℕ}

namespace Pieces

def reindex {ι τ : Type} [Fintype ι] [Fintype τ] (H : ι → Set Plane) (T : τ → Set Plane)
    (hH : ∀ i, (H i).Subsingleton ∨ TransversePiece V (H i))
    (hT : ∀ i, TangentPiece V (T i))
    (hc : ∀ x ∈ s, V x = 0 ∨ (∃ i, x ∈ H i) ∨ (∃ i, x ∈ T i)) :
    Pieces V s (Fintype.card ι) (Fintype.card τ) where
  hit j := H ((Fintype.equivFin ι).symm j)
  tangent j := T ((Fintype.equivFin τ).symm j)
  hit_type _ := hH _
  tangent_type _ := hT _
  cover x hx := by
    rcases hc x hx with h|⟨i,h⟩|⟨i,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Fintype.equivFin ι i,by simpa⟩)
    exact Or.inr (Or.inr ⟨Fintype.equivFin τ i,by simpa⟩)

def collect {k : ℕ} {b : Fin k → Set Plane} (p : ∀ i, Pieces V (b i) n m) :
    Pieces V (⋃ i, b i) (k*n) (k*m) := by
  let H := fun i : Fin k × Fin n => (p i.1).hit i.2
  let T := fun i : Fin k × Fin m => (p i.1).tangent i.2
  have h : ∀ x ∈ ⋃ i, b i, V x = 0 ∨ (∃ i, x ∈ H i) ∨ (∃ i, x ∈ T i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases (p i).cover _ hi with h|⟨j,h⟩|⟨j,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨(i,j),h⟩)
    exact Or.inr (Or.inr ⟨(i,j),h⟩)
  simpa using reindex H T (fun i => (p i.1).hit_type _) (fun i => (p i.1).tangent_type _) h

def subdivision {α : Type} {K : Set Plane} (p : Pieces V s n m) (C : α → Set Plane)
    (ho : ∀ i, IsOpen (C i)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hv : ∀ x ∈ K, (V x).1 = 0 → x ∉ ⋃ i, C i)
    (hc : ∀ x ∈ K, x ∉ ⋃ i, C i → V x = 0 ∨ x ∈ s) : Subdivision K α n m V where
  cell := C
  open_cell := ho
  disjoint := hd
  vertical := hv
  hit := p.hit
  tangent := p.tangent
  hit_type := p.hit_type
  tangent_type := p.tangent_type
  cover x hx h := (hc _ hx h).elim Or.inl (p.cover x)

end Pieces

def Classified (V : Plane → Plane) (σ v : ℝ → Plane) (I : Set ℝ) :=
  (∀ t ∈ I, V (σ t) = 0) ∨ (∀ t ∈ I, det (V (σ t)) (v t) ≠ 0) ∨
    ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0

variable {σ v : ℝ → Plane} {I : Set ℝ}

theorem classify_cut (ho : IsOpen I) (hi : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hc : ContinuousOn v I)
    {S : Finset ℝ} (hk : S.card ≤ n)
    (h : ∀ k : Fin (n+1), Classified V σ v (I ∩ Cuts.gap S k.val)) :
    Nonempty (Pieces V (σ '' I) (n+(n+1)) (n+1)) := by
  obtain ⟨f,hf⟩ := Cuts.enumerate S hk
  have hg (k : Fin (n+1)) : ∃ H T : Set Plane,
      (H.Subsingleton ∨ TransversePiece V H) ∧ TangentPiece V T ∧
      ∀ t ∈ I ∩ Cuts.gap S k.val, V (σ t) = 0 ∨ σ t ∈ H ∨ σ t ∈ T := by
    let J := I ∩ Cuts.gap S k.val
    have hJ : J.OrdConnected := hi.inter (Cuts.connected_gap S k.val)
    rcases h k with h|h|h
    · exact ⟨∅,∅,Or.inl subsingleton_empty,empty_tangent V,fun t ht => Or.inl (h t ht)⟩
    · exact ⟨σ '' J,∅,Or.inr ⟨J,σ,v,rfl,hJ,fun t ht => hd t ht.1,hc.mono inter_subset_left,h⟩,
        empty_tangent V,fun t ht => Or.inr (Or.inl (mem_image_of_mem _ ht))⟩
    exact ⟨∅,σ '' J,Or.inl subsingleton_empty,⟨J,σ,v,rfl,ho.inter (Cuts.open_gap S k.val),hJ,
      fun t ht => hd t ht.1,hc.mono inter_subset_left,h⟩,
      fun t ht => Or.inr (Or.inr (mem_image_of_mem _ ht))⟩
  choose H T hH hT hcover using hg
  let h' := Sum.elim (fun i : Fin n => {σ (f i)}) H
  have hh (j) : (h' j).Subsingleton ∨ TransversePiece V (h' j) := by
    rcases j with i | i
    · exact Or.inl subsingleton_singleton
    exact hH i
  have hm : ∀ x ∈ σ '' I, V x = 0 ∨ (∃ i, x ∈ h' i) ∨ (∃ i, x ∈ T i) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hb : t ∈ S
    · obtain ⟨i,hi⟩ := hf t hb
      exact Or.inr (Or.inl ⟨Sum.inl i,by simp [h',hi]⟩)
    obtain ⟨i,hi⟩ := Cuts.find S hk hb
    rcases hcover i _ ⟨ht,hi⟩ with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Sum.inr i,h⟩)
    exact Or.inr (Or.inr ⟨i,h⟩)
  exact ⟨by simpa using Pieces.reindex h' T hh hT hm⟩

end
end Hilbert16.Geometry
