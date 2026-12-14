module

public import Hilbert16.Flags.CrossAssembly
public import Hilbert16.Flags.SideOperation

@[expose] public section

/-! The increment at a moving interface subtracts the lower
child at its own input. Its comparison function can therefore
differ from evaluating the formal increment at either input. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

def Released (y : X → Point n Y) (W : X → ℂ) (l : Filter X) (D : Tree n Y (q+1)) (f : X → ℂ) :=
  Support.Transitions l (Complex.re ∘ W) f D.support (crossingTerm y W D)

theorem Released.product (h : Released y W l D f) (k : Released y W l E g)
    (hv : ∀ᶠ z in l,0 ≤ (W z).re) : Released y W l (D.product E) (f*g) := by
  intro d
  rw [crossed_product]
  exact Support.Transitions.product h k (Support.Transitions.orders h hv) (Support.Transitions.orders k hv) hv d

def readCut (y : X → Point n Y) (W : X → ℂ) (D : Tree n Y (q+1)) (d : ℝ) :=
  ∑ t ∈ D.support.cut d,crossingTerm y W D t

theorem readCut_lift (d : ℝ) : readCut y W V.lift d = if 0 ≤ d then V.root ∘ y else 0 := by
  change (∑ t ∈ Support.origin.cut d,crossingTerm y W V.lift t) = _
  by_cases hd : 0 ≤ d
  · have he : Support.origin.cut d = {0} := by ext t; simp [Support.origin]; rintro rfl; exact hd
    rw [he,ite_eq_left hd,Finset.sum_singleton]
    ext; simp [crossingTerm,lift,next,Expansion.weight]
  have he : Support.origin.cut d = ∅ := by ext t; simp [Support.origin]; rintro rfl; exact lt_of_not_ge hd
  simp [he,hd]

theorem Released.lift (hb : Subexponential l U (V.root ∘ y)) : Released y W l V.lift (V.root ∘ y) := by
  intro d
  change Estimate _ _ (_ - readCut y W V.lift d) _
  rw [readCut_lift]
  split
  · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  rename_i hd
  rw [sub_zero]
  exact Estimate.of_subexponential hb (lt_of_not_ge hd)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem readCut_increment (hl : D.Legal J) (d : ℝ) :
    readCut y W D.increment d = readCut y W D d - readCut y W (D.next 0).lift d := by
  rw [readCut_lift]
  have he : readCut y W D.increment d = ∑ t ∈ (D.support.cut d).erase 0,crossingTerm y W D t := by
    change (∑ t ∈ D.support.erase.cut d,_) = _
    rw [Support.cut_erase]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [crossingTerm,increment,next,ite_eq_right (Finset.mem_erase.mp ht).1]
  rw [he,readCut]
  by_cases hd : 0 ∈ D.support.cut d
  · rw [ite_eq_left (Support.mem_cut.mp hd).2,eq_sub_iff_add_eq]
    have hh := Finset.sum_erase_add _ (crossingTerm y W D) hd
    have hz : crossingTerm y W D 0 = (D.next 0).root ∘ y := by
      ext; simp [crossingTerm,Expansion.weight]
    rwa [hz] at hh
  rw [Finset.erase_eq_of_notMem hd]
  by_cases ha : 0 ≤ d
  · have hz := hl.unroll.1 0 (fun hx => hd (Support.mem_cut.mpr ⟨hx,ha⟩))
    rw [ite_eq_left ha,hz,zero_root,show (0 : Point n Y → ℂ) ∘ y = 0 from rfl,sub_zero]
  simp [ha]

theorem Released.increment (h : Released y W l D f) (hl : D.Legal J)
    (hb : Subexponential l U ((D.next 0).root ∘ y)) :
    Released y W l D.increment (f - (D.next 0).root ∘ y) := by
  intro d
  change Estimate _ _ (_ - readCut y W D.increment d) _
  rw [readCut_increment hl]
  have hh := (h d).sub ((Released.lift hb) d)
  rw [sub_sub_sub_comm] at hh
  exact hh

end Hilbert16.Transfer.Tree
