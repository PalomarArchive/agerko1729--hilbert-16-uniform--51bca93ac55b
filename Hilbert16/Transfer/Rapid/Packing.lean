module

public import Hilbert16.Transfer.Rapid.Trace

@[expose] public section

/-! In a word containing a cheap layer charge, each charge
window of bounded width occurs a bounded number of times.
The estimate is linear in this cheap charge, independently
of the positions of the windows. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

namespace State
variable {s t : State} {u : List State}

lemma small (hu : u.Pairwise Ahead) (hs : s ∈ u) (ht : t ∈ u) : s.left ≤ t.slow ∨ s.right ≤ t.slow := by
  induction u with
  | nil => simp at hs
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hu
    rcases List.mem_cons.mp hs with rfl|hs₁ <;> rcases List.mem_cons.mp ht with rfl|ht
    · exact Or.inl (Nat.le_add_right ..)
    · exact Or.inr ((ha _ ht).2.1.trans (Nat.le_add_left ..))
    · exact Or.inl ((ha _ hs₁).1.trans (Nat.le_add_right ..))
    exact ih hu hs₁ ht

def box (j n : ℕ) (s : State) : Bool × Fin (n+2*j+1) :=
  (decide (s.left ≤ j),⟨(s.key % (n+2*j+1)).toNat,by
    have hp : 0 < (n:ℤ)+2*j+1 := by omega
    have := Int.emod_lt_of_pos s.key hp
    omega⟩)

lemma apart (ha : Ahead s t) (_hs : s.left ≤ j ∨ s.right ≤ j) (ht : t.left ≤ j ∨ t.right ≤ j)
    (hu : s.slow ≤ t.slow+n) (hv : t.slow ≤ s.slow+n) : box j n s ≠ box j n t := by
  intro h
  have hn : 0 < (n:ℤ)+2*j+1 := by omega
  have he : s.left ≤ j ↔ t.left ≤ j := by simpa [box] using congrArg Prod.fst h
  have hq : 0 < t.key-s.key ∧ t.key-s.key < (n:ℤ)+2*j+1 := by
    unfold slow at hu hv
    unfold Ahead key at ha
    unfold key
    omega
  have hh := congrArg (fun x => x.2.val) h
  simp only [box] at hh
  have hm : t.key % ((n:ℤ)+2*j+1) = s.key % ((n:ℤ)+2*j+1) := by
    have := Int.emod_nonneg s.key hn.ne'
    have := Int.emod_nonneg t.key hn.ne'
    omega
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_of_lt hq.1.le hq.2] at hm
  omega

lemma pack (hu : u.Pairwise Ahead) (hs : s ∈ u) (hj : s.slow ≤ j) (color : State → Fin m)
    (hc : ∀ t ∈ u, ∀ v ∈ u, color t=color v → t.slow ≤ v.slow+n) :
    u.length ≤ m*(2*(n+2*j+1)) := by
  let φ := fun s => (color s,box j n s)
  have hw (a) (ha : a ∈ u) : a.left ≤ j ∨ a.right ≤ j :=
    (small hu ha hs).imp (·.trans hj) (·.trans hj)
  have hd : (u.map φ).Nodup := by
    apply List.pairwise_map.mpr
    refine hu.imp_of_mem fun {_a _b} ha hb hab he => ?_
    have he' := congrArg Prod.fst he
    exact apart hab (hw _ ha) (hw _ hb) (hc _ ha _ hb he') (hc _ hb _ ha he'.symm) (congrArg Prod.snd he)
  simpa using hd.length_le_card

end State

lemma Layers.packing (R : Layers L ω) {w : List I} (hl : l.Subperm (L.costs w)) (ha : label ω i j ∈ l)
    (color : State → Fin m) (hc : ∀ s t, s.charge ω ∈ l → t.charge ω ∈ l → color s=color t → s.slow ≤ t.slow+n) :
    l.length ≤ m*(2*(n+2*j+1)) := by
  rw [R.costs] at hl
  obtain ⟨v,hv,hl⟩ := hl
  obtain ⟨u,hu,rfl⟩ := List.sublist_map_iff.mp hl
  obtain ⟨s,hs,he⟩ := List.mem_map.mp (hv.mem_iff.mpr ha)
  have hj : s.slow ≤ j := by
    have he := congrArg Prod.fst he
    exact Nat.cast_le.mp (le_of_mul_le_mul_left he.le R.pos)
  have hw (a : State) (ha : a ∈ u) : a.charge ω ∈ l :=
    hv.mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← hv.length_eq,List.length_map]
  exact State.pack ((R.walk_order w 0).sublist hu) hs hj color fun a ha b hb => hc a b (hw a ha) (hw b hb)

end Rapid
end Hilbert16.Transfer.Cluster
