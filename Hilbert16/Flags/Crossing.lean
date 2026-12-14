module

public import Hilbert16.Flags.SideAlgebra
public import Hilbert16.Flags.PhaseBounded

@[expose] public section

/-! Transitions across two levels may sample different input points.
The normalizing phase is common to the operands. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Expansion
variable {X Y : Type} {n q : ℕ}
  (x y : X → Point n Y) (W : X → ℂ)
  {D E : Tree n Y (q+1)} {J : Set Y} {l : Filter X}

def crossingTerm (D : Tree n Y (q+1)) (t : ℝ) := weight W (-t) * ((D.next t).root ∘ y)
def crossingError (D : Tree n Y (q+1)) (d : ℝ) :=
  Collars.errorAt W (D.root ∘ x) (fun t => (D.next t).root ∘ y) (D.support.cut d)

def Crossing (l : Filter X) (D : Tree n Y (q+1)) :=
  Support.Transitions l (fun z => (W z).re) (D.root ∘ x) D.support (crossingTerm y W D)

lemma crossing_iff {D : Tree n Y (q+1)} : Crossing x y W l D ↔
    ∀ d,Estimate l (fun z => (W z).re) (crossingError x y W D d) d := Iff.rfl

lemma sum_at {I : Type*} (s : Finset I) {D : I → Tree n Y q} :
    (Tree.sum s D).root ∘ x = ∑ j ∈ s,(D j).root ∘ x := by
  ext; simp [sum_root]

lemma crossed_product (d : ℝ) :
    (∑ t ∈ (D.product E).support.cut d, crossingTerm y W (D.product E) t) =
      ∑ a ∈ D.support.below E.support d, crossingTerm y W D a.1 * crossingTerm y W E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change weight W (-t) *
    ((Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root ∘ y) = _
  rw [sum_at,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← weight_mul]
  exact mul_mul_mul_comm _ _ _ _

variable {x y W}
theorem Crossing.product (h : Crossing x y W l D) (k : Crossing x y W l E)
    (hv : ∀ᶠ z in l,0 ≤ (W z).re) : Crossing x y W l (D.product E) := by
  intro d
  rw [crossed_product,Tree.product_root]
  exact Support.Transitions.product h k (Support.Transitions.orders h hv) (Support.Transitions.orders k hv) hv d

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Crossing.sum {I : Type*} (s : Finset I) {D : I → Tree n Y (q+1)}
    (hl : ∀ t ∈ s,(D t).Legal J) (h : ∀ t ∈ s,Crossing x y W l (D t)) :
    Crossing x y W l (Tree.sum s D) := by
  intro d
  have he : crossingError x y W (Tree.sum s D) d = ∑ t ∈ s, crossingError x y W (D t) d := by
    change _ ∘ x - ∑ t ∈ _,crossingTerm y W _ t = ∑ t ∈ s,((D t).root ∘ x-∑ u ∈ _,crossingTerm y W _ u)
    rw [sum_at,Finset.sum_sub_distrib]
    congr 1
    have hx (u : ℝ) : crossingTerm y W (Tree.sum s D) u = ∑ t ∈ s,crossingTerm y W (D t) u := by
      change weight W (-u) * ((Tree.sum s fun t => (D t).next u).root ∘ y) = _
      rw [sum_at,Finset.mul_sum]
      rfl
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    symm
    refine Finset.sum_subset (Support.cut_subset s (fun t => (D t).support) ht d) fun u hu hn => ?_
    have hb : u ∉ (D t).support.set := fun hv => hn (Support.mem_cut.mpr ⟨hv,(Support.mem_cut.mp hu).2⟩)
    rw [crossingTerm,(hl t ht).unroll.1 _ hb,Tree.zero_root]
    ext; simp
  change Estimate _ _ (crossingError x y W _ d) d
  rw [he]
  exact Estimate.sum fun t ht => h t ht d

end Hilbert16.Transfer.Tree
