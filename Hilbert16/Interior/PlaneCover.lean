module

public import Hilbert16.Interior.PlaneLocus
public import Hilbert16.Interior.RegularCover
public import Hilbert16.Interior.Stratify

@[expose] public section

/-! # Assembling a uniform geometric cover from classified images -/

noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry

def Classed (V : Plane → Plane) (A : Set Plane) (n : ℕ) :=
  ∃ S : Finset (Set Plane), S.card ≤ n ∧ (∀ s ∈ S, Kind V s) ∧ ∀ x ∈ A, ∃ s ∈ S, x ∈ s

variable {V : Plane → Plane} {A B : Set Plane} {n m : ℕ}

namespace Classed

theorem empty : Classed V ∅ 0 := ⟨∅,by simp,by simp,by simp⟩

theorem mono (h : Classed V A n) (h' : B ⊆ A) : Classed V B n := by
  obtain ⟨S,hs,ht,h⟩ := h
  exact ⟨S,hs,ht,fun x hx => h x (h' hx)⟩

theorem union (h : Classed V A n) (h' : Classed V B m) : Classed V (A ∪ B) (n+m) := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  obtain ⟨T,hs',ht',h'⟩ := h'
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs hs'),?_,?_⟩
  · exact fun s hs => (Finset.mem_union.mp hs).elim (ht s) (ht' s)
  rintro x (hx|hx)
  · obtain ⟨s,hs,he⟩ := h x hx
    exact ⟨s,Finset.mem_union_left _ hs,he⟩
  obtain ⟨s,hs,he⟩ := h' x hx
  exact ⟨s,Finset.mem_union_right _ hs,he⟩

theorem pieces (h : Classed V A n) : Nonempty (Pieces V A n n) := by
  classical
  obtain ⟨S,hs,ht,h⟩ := h
  let j : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa using hs))
  let f := fun i => if h : ∃ s, j s = i then (Classical.choose h : ↥S).val else ∅
  have he (s : ↥S) : f (j s) = s.val := by
    have h' : ∃ w, j w = j s := ⟨s,rfl⟩
    unfold f
    rw [dite_eq_left h',j.injective (Classical.choose_spec h')]
  let H := fun i => if (f i).Subsingleton ∨ TransversePiece V (f i) then f i else ∅
  let T := fun i => if TangentPiece V (f i) then f i else ∅
  refine ⟨⟨H,T,?_,?_,?_⟩⟩
  · intro i
    unfold H
    split_ifs with hi
    · exact hi
    exact Or.inl subsingleton_empty
  · intro i
    unfold T
    split_ifs with hi
    · exact hi
    exact empty_tangent _
  intro x hx
  obtain ⟨s,hs,hx⟩ := h _ hx
  let i := j ⟨s,hs⟩
  have he' : f i = s := he _
  rcases ht s hs with hk|hk|hk|hk
  · exact Or.inr (Or.inl ⟨i,by simpa [H,he',hk] using hx⟩)
  · exact Or.inl (hk _ hx)
  · exact Or.inr (Or.inl ⟨i,by simpa [H,he',hk] using hx⟩)
  exact Or.inr (Or.inr ⟨i,by simpa [T,he',hk] using hx⟩)

theorem components {X : Type} [TopologicalSpace X] {s : Set X} {u : X → Plane}
    (hn : ENat.card (ConnectedComponents X) ≤ n)
    (hk : ∀ x ∈ s, Kind V (u '' connectedComponent x)) : Classed V (u '' s) n := by
  classical
  let C := ConnectedComponents X
  have : Finite C := ENat.card_lt_top.mp (hn.trans_lt (ENat.natCast_lt_top n))
  let : Fintype C := Fintype.ofFinite _
  have hn' : Fintype.card C ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hn
    exact_mod_cast hn
  choose x hx using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  let A := fun c => u '' connectedComponent (x c)
  let S := (Finset.univ.image A).filter (Kind V)
  refine ⟨S,(Finset.card_filter_le ..).trans (Finset.card_image_le.trans hn'),
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let c := ConnectedComponents.mk z
  have he : A c = u '' connectedComponent z := by
    unfold A
    rw [ConnectedComponents.coe_eq_coe.mp (hx c)]
  exact ⟨A c,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c),he.symm ▸ hk z hz⟩,
    he.symm ▸ mem_image_of_mem _ mem_connectedComponent⟩

end Classed

variable {α P X : Type} (p : α → P) (u : P × X → Plane) (W : α → Plane → Plane)

def cover : RegularCover.Cover P X where
  good s := ∃ n, ∀ a, Classed (W a) ((fun x => u (p a,x)) '' s (p a)) n
  empty := ⟨0,fun _ => by rw [image_empty]; exact Classed.empty⟩
  mono h ht := by
    obtain ⟨n,hn⟩ := ht
    exact ⟨n,fun a => (hn a).mono (image_mono (h _))⟩
  union hs ht := by
    obtain ⟨n,hn⟩ := hs
    obtain ⟨m,hm⟩ := ht
    exact ⟨n+m,fun a => by rw [image_union]; exact (hn a).union (hm a)⟩

end Hilbert16.Geometry
