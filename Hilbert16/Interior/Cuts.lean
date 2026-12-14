module

public import Hilbert16.Geometry

@[expose] public section

/-!
# A uniform stratification of a parameterized boundary cut

Splitting the parameter interval at k exceptional times
produces at most k+1 open intervals. Injectivity of the
arc parametrization is unnecessary for the crossing bound.
-/

namespace Hilbert16.Geometry

open Dulac Filter Set
open scoped Topology

noncomputable section

namespace Cuts

variable (S : Finset ℝ)

def below (x : ℝ) := S.filter (fun z => z < x)

def gap (k : ℕ) := {x : ℝ | x ∉ S ∧ (below S x).card = k}

theorem monotone : Monotone (below S) := by
  intro a b hab t ht
  obtain ⟨hs,ha⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hs,ha.trans_le hab⟩

theorem open_gap (k : ℕ) : IsOpen (gap S k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hc⟩
  have hs : ∀ᶠ y in 𝓝 x, ∀ t ∈ S, t ≠ y ∧ (t < y ↔ t < x) := by
    apply (eventually_all_finset S).mpr
    intro t ht
    have hn : t ≠ x := fun e => hx (e ▸ ht)
    rcases lt_or_gt_of_ne hn with h|h
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨hy.ne,iff_of_true hy h⟩
    filter_upwards [gt_mem_nhds h] with y hy
    exact ⟨hy.ne',iff_of_false hy.not_gt h.not_gt⟩
  filter_upwards [hs] with y hy
  have he : below S y = below S x := Finset.filter_congr fun t ht => (hy t ht).2
  exact ⟨fun h => (hy y h).1 rfl,he ▸ hc⟩

theorem connected_gap (k : ℕ) : (gap S k).OrdConnected := by
  refine ⟨fun a ha b hb t ht => ?_⟩
  have he : below S a = below S b :=
    Finset.eq_of_subset_of_card_le (monotone S (ht.1.trans ht.2)) (by rw [ha.2,hb.2])
  have ht' : below S t = below S a :=
    le_antisymm ((monotone S ht.2).trans he.ge) (monotone S ht.1)
  refine ⟨fun h => ?_,ht' ▸ ha.2⟩
  have htb : t < b := ht.2.lt_of_ne (fun e => hb.1 (e ▸ h))
  have hm : t ∈ below S b := Finset.mem_filter.mpr ⟨h,htb⟩
  rw [← he] at hm
  exact (Finset.mem_filter.mp hm).2.not_ge ht.1

theorem find {k : ℕ} (hk : S.card ≤ k) {x : ℝ} (hx : x ∉ S) :
    ∃ j : Fin (k+1), x ∈ gap S j.val := by
  exact ⟨⟨(below S x).card,Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hk)⟩,hx,rfl⟩

theorem enumerate {k : ℕ} (hk : S.card ≤ k) : ∃ f : Fin k → ℝ, ∀ x ∈ S, ∃ j, f j = x := by
  have h : Fintype.card S ≤ k := by simpa using hk
  let i := Fin.castLEEmb h
  let e : S ↪ Fin k := (Fintype.equivFin S).toEmbedding.trans i
  let f := fun j => if h : ∃ x, e x = j then (Classical.choose h).val else 0
  refine ⟨f,fun x hx => ?_⟩
  let u : S := ⟨x,hx⟩
  have he : ∃ t, e t = e u := ⟨u,rfl⟩
  refine ⟨e u,?_⟩
  unfold f
  rw [dite_eq_left he,e.injective (Classical.choose_spec he)]

end Cuts

structure Pieces (V : Plane → Plane) (s : Set Plane) (r t : ℕ) where
  hit : Fin r → Set Plane
  tangent : Fin t → Set Plane
  hit_type : ∀ i, (hit i).Subsingleton ∨ TransversePiece V (hit i)
  tangent_type : ∀ i, TangentPiece V (tangent i)
  cover : ∀ x ∈ s, V x = 0 ∨ (∃ i, x ∈ hit i) ∨ (∃ i, x ∈ tangent i)

theorem empty_tangent (V : Plane → Plane) : TangentPiece V ∅ := by
  exact ⟨∅,fun _ => 0,fun _ => 0,by simp,isOpen_empty,ordConnected_empty,by simp,
    continuousOn_const,by simp⟩

end
end Hilbert16.Geometry
