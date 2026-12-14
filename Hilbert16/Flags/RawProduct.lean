module

public import Hilbert16.Transfer.Tree.Assemble
public import Hilbert16.Transfer.Tree.Holo

@[expose] public section

/-! Convolution of actual trees at each parent, before discarding cancellations. -/

noncomputable section
open Function Filter Set Topology
open scoped Pointwise
namespace Hilbert16.Transfer
open Flags
namespace Support
variable (S T : Support)

def plus : Support := ⟨S.set + T.set,S.finite.add T.finite⟩

def pairs (a : ℝ) := Finset.antidiagonal S.finite.isWF.isPWO T.finite.isWF.isPWO a

@[simp] theorem mem_pairs {a : ℝ} {p : ℝ × ℝ} :
    p ∈ S.pairs T a ↔ p.1 ∈ S.set ∧ p.2 ∈ T.set ∧ p.1+p.2 = a :=
  Finset.mem_antidiagonal

theorem pairs_empty {a : ℝ} (ha : a ∉ (S.plus T).set) : S.pairs T a = ∅ := by
  ext p
  simp only [mem_pairs,Finset.notMem_empty,iff_false]
  exact fun h => ha ⟨p.1,h.1,p.2,h.2.1,h.2.2⟩

def below (d : ℝ) := ((S.plus T).cut d).biUnion (S.pairs T)

theorem disjoint (d : ℝ) : (↑((S.plus T).cut d) : Set ℝ).PairwiseDisjoint (S.pairs T) := by
  intro a _ b _ h
  exact Finset.disjoint_left.mpr fun p hp hq => h
    (((S.mem_pairs T).mp hp).2.2.symm.trans ((S.mem_pairs T).mp hq).2.2)

@[simp] theorem mem_below {d : ℝ} {p : ℝ × ℝ} :
    p ∈ S.below T d ↔ p.1 ∈ S.set ∧ p.2 ∈ T.set ∧ p.1+p.2 ≤ d := by
  simp only [below,Finset.mem_biUnion,mem_cut,mem_pairs]
  constructor
  · rintro ⟨a,⟨_,ha⟩,hp,hq,rfl⟩
    exact ⟨hp,hq,ha⟩
  rintro ⟨hp,hq,ha⟩
  exact ⟨_,⟨⟨_,hp,_,hq,rfl⟩,ha⟩,hp,hq,rfl⟩

theorem below_subset {a d r : ℝ} (hs : a ∈ lowerBounds S.set) (ht : a ∈ lowerBounds T.set)
    (hr : d ≤ a+r) : S.below T d ⊆ S.cut r ×ˢ T.cut r := by
  intro p hp
  obtain ⟨hx,hy,hh⟩ := (S.mem_below T).mp hp
  exact Finset.mem_product.mpr ⟨mem_cut.mpr ⟨hx,by linarith [ht hy]⟩,mem_cut.mpr ⟨hy,by linarith [hs hx]⟩⟩

end Support

namespace Tree
variable {n q : ℕ} {Y : Type}

def product : {q : ℕ} → Tree n Y q → Tree n Y q → Tree n Y q
  | 0,U,V => .pair (U.values * V.values)
  | _+1,U,V => .step (U.root * V.root) (U.support.plus V.support)
    (fun t => sum (U.support.pairs V.support t) fun p => product (U.next p.1) (V.next p.2))

@[simp] theorem product_root (U V : Tree n Y q) : (product U V).root = U.root * V.root := by
  cases q with
  | zero => cases U; cases V; rfl
  | succ q => rfl

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

theorem Legal.product {U V : Tree n Y q} (hU : U.Legal J) (hV : V.Legal J) :
    (Tree.product U V).Legal J := by
  induction q with
  | zero => cases U; cases V; exact fun σ _ h => (hU σ _ h).mul (hV σ _ h)
  | succ q ih =>
    refine ⟨fun t ht => sum_zero _ fun p hp => ?_,fun t => legal_sum _ fun p _ =>
      ih (hU.unroll.2 _) (hV.unroll.2 _)⟩
    rw [Support.pairs_empty _ _ ht] at hp
    exact (Finset.notMem_empty p hp).elim

end Tree
end Hilbert16.Transfer
