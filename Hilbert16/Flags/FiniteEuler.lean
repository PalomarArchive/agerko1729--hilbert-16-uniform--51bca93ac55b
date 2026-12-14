module

public import Hilbert16.Flags.SideAlgebra

@[expose] public section

/-! Multiplication of a formal row by a true function which
has no negative exponent at the current level. The formal
row need not have a representative at that level. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Support
open Expansion
variable {X : Type} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}
    {S T : Support} {P Q : ℝ → X → ℂ}

def through (S : Support) (d : ℝ) : Support := ⟨S.cut d,S.finite.mono (fun _ h => (mem_cut.mp h).1)⟩

theorem Orders.partial (h : Orders l V S P) (d : ℝ) :
    Transitions l V (∑ t ∈ S.cut d,P t) (S.through d) P := by
  intro r
  have hs : (S.through d).cut r ⊆ S.cut d := fun _ h => (mem_cut.mp h).1
  rw [← Finset.sum_sdiff hs,add_sub_cancel_right]
  refine Estimate.sum fun t ht => ?_
  obtain ⟨ht,hr⟩ := Finset.mem_sdiff.mp ht
  exact h t (mem_cut.mp ht).1 r (lt_of_not_ge fun he => hr (mem_cut.mpr ⟨ht,he⟩))

theorem Orders.product_partial (h : Orders l V S P) (k : Transitions l V G T Q)
    (hv : ∀ᶠ x in l,0 ≤ V x) (ht : 0 ∈ lowerBounds T.set) (d : ℝ) :
    Estimate l V ((∑ t ∈ S.cut d,P t)*G - ∑ p ∈ S.below T d,P p.1 * Q p.2) d := by
  have he : (S.through d).below T d = S.below T d := by
    ext u
    rw [mem_below,mem_below]
    constructor
    · exact fun h => ⟨(mem_cut.mp h.1).1,h.2⟩
    rintro ⟨h₁,h₂,h₃⟩
    exact ⟨mem_cut.mpr ⟨h₁,(le_add_of_nonneg_right (ht h₂)).trans h₃⟩,h₂,h₃⟩
  let f := h.partial d
  rw [← he]
  exact f.product k (f.orders hv) (k.orders hv) hv d

end Hilbert16.Transfer.Support
