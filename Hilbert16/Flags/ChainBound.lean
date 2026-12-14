module

public import Hilbert16.Flags.ChainCenter

@[expose] public section

/-! Only finitely many chains can transmit a change of bounded background. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags TrialSegment
variable {α : Type} (D : System α) (c : Fin (D.n+1) → ℝ)

theorem changes_ordered {s} (h : D.changes c s) : List.Pairwise (· < ·) s := by
  rcases h with rfl|⟨i,_,_,rfl|⟨t,ht,rfl⟩⟩
  · simp
  · simp
  exact ht.ordered

theorem changes_finite : {s | D.changes c s}.Finite := by
  refine (short (Fin (D.n+1)) (D.n+2)).finite_toSet.subset fun s hs => mem_short.mpr ?_
  have h := (D.changes_ordered c hs).nodup.length_le_card
  rw [Fintype.card_fin] at h
  omega

theorem worst_chain : ∃ s,D.changes c s ∧ ∀ e,D.CoversLoss c e ↔ D.cost s < e := by
  have hs : {s | D.changes c s}.Nonempty := ⟨[],.inl rfl⟩
  have ht := (D.changes_finite c).image D.cost
  obtain ⟨u,⟨s,hs',rfl⟩,hm⟩ := ht.exists_maximal (hs.image _)
  refine ⟨s,hs',fun e => ⟨fun h => h s hs',fun h t ht => ?_⟩⟩
  by_cases he : D.cost t ≤ D.cost s
  · exact he.trans_lt h
  exact (he (hm (mem_image_of_mem _ ht) (le_of_not_ge he))).elim

end Hilbert16.Insertion.System


