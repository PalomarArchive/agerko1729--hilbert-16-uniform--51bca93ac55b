module

public import Hilbert16.Interior.Stratify
public import Hilbert16.Interior.Projections

@[expose] public section

/-! # Boundary arcs with uniformly projected exceptional sets (§12.34) -/

noncomputable section
open Dulac Set

namespace Hilbert16.Geometry

variable {α : Type} {V : α → Plane → Plane}
  {σ v : α → ℝ → Plane} {I : α → Set ℝ}

theorem projected_cuts (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a))
    (hz : Projection.Uniform (fun a => {t ∈ I a | V a (σ a t) = 0}))
    (he : Projection.Uniform (fun a => {t ∈ I a | det (V a (σ a t)) (v a t) = 0})) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  classical
  obtain ⟨r,hr⟩ := hz
  obtain ⟨s,hs⟩ := he
  refine ⟨r+s,fun a => ?_⟩
  obtain ⟨R,hr,hR⟩ := hr a
  obtain ⟨S,hs,hS⟩ := hs a
  apply classify_cut (ho a) (hi a) (hd a) (hc a)
    ((Finset.card_union_le R S).trans (Nat.add_le_add hr hs))
  intro k
  let J := I a ∩ Cuts.gap (R ∪ S) k.val
  have hj : J.OrdConnected := (hi a).inter (Cuts.connected_gap _ _)
  have hav : ∀ t ∈ J, t ∉ R ∪ S := fun _ h => h.2.1
  by_cases h : ∃ t ∈ J, V a (σ a t) = 0
  · obtain ⟨t,ht,h⟩ := h
    exact Or.inl fun u hu => ((hR.mono Finset.subset_union_left hj hav _ ht _ hu).mp ⟨ht.1,h⟩).2
  push Not at h
  by_cases h' : ∃ t ∈ J, det (V a (σ a t)) (v a t) = 0
  · obtain ⟨t,ht,h'⟩ := h'
    exact Or.inr (Or.inr fun u hu => ⟨h _ hu,
      ((hS.mono Finset.subset_union_right hj hav _ ht _ hu).mp ⟨ht.1,h'⟩).2⟩)
  push Not at h'
  exact Or.inr (Or.inl h')

end Hilbert16.Geometry
