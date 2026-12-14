module

public import Hilbert16.Flags.RawProduct

@[expose] public section

/-!
# Multiplication of finite transitions

There is no convergence hypothesis. Expand both factors through
a cutoff depending on lower bounds for both supports. Every
pair removed from the resulting rectangle has strict slack.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Transfer.Support
open Expansion
variable {X : Type*} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}
  {S T : Support} {P Q : ℝ → X → ℂ}

def Transitions (l : Filter X) (V : X → ℝ) (F : X → ℂ) (S : Support) (P : ℝ → X → ℂ) :=
  ∀ r : ℝ, Estimate l V (F - ∑ t ∈ S.cut r, P t) r

def Orders (l : Filter X) (V : X → ℝ) (S : Support) (P : ℝ → X → ℂ) :=
  ∀ t ∈ S.set, ∀ b : ℝ, b < t → Estimate l V (P t) b

theorem Orders.pair (hP : Orders l V S P) (hQ : Orders l V T Q)
    {x y d : ℝ} (hx : x ∈ S.set) (hy : y ∈ T.set) (hd : d < x+y) :
    Estimate l V (P x * Q y) d := by
  let a := (d+x-y)/2
  have ha : a < x := by dsimp [a]; linarith
  have hb : d-a < y := by dsimp [a]; linarith
  simpa only [add_sub_cancel] using (hP x hx a ha).mul (hQ y hy (d-a) hb)

theorem Transitions.product (hF : Transitions l V F S P) (hG : Transitions l V G T Q)
    (hP : Orders l V S P) (hQ : Orders l V T Q) (hV : ∀ᶠ x in l, 0 ≤ V x) (d : ℝ) :
    Estimate l V (F*G - ∑ p ∈ S.below T d, P p.1 * Q p.2) d := by
  obtain ⟨a,ha⟩ := (S.finite.union T.finite).bddBelow
  have hS : a ∈ lowerBounds S.set := fun _ h => ha (.inl h)
  have hT : a ∈ lowerBounds T.set := fun _ h => ha (.inr h)
  let r := max (d-a+1) (d/2)
  have hr : d ≤ r+(a-1) := by unfold r; linarith only [le_max_left (d-a+1) (d/2)]
  have ht : d ≤ r+r := by unfold r; linarith only [le_max_right (d-a+1) (d/2)]
  let U := ∑ t ∈ S.cut r, P t
  let W := ∑ t ∈ T.cut r, Q t
  have hu : Estimate l V U (a-1) := Estimate.sum fun t hi =>
    hP t (mem_cut.mp hi).1 _ ((sub_one_lt a).trans_le (hS (mem_cut.mp hi).1))
  have hw : Estimate l V W (a-1) := Estimate.sum fun t hi =>
    hQ t (mem_cut.mp hi).1 _ ((sub_one_lt a).trans_le (hT (mem_cut.mp hi).1))
  have he : Estimate l V (F*G - U*W) d := by
    rw [show F*G - U*W = (F-U)*(G-W) + (F-U)*W + (G-W)*U from by ring]
    exact ((((hF r).mul (hG r)).weaken hV ht).add (((hF r).mul hw).weaken hV hr)).add
      (((hG r).mul hu).weaken hV hr)
  let Z := S.cut r ×ˢ T.cut r
  let B := S.below T d
  let g := fun p : ℝ × ℝ => P p.1 * Q p.2
  have hB : B ⊆ Z := S.below_subset T hS hT (by linarith)
  have hZ : ∑ p ∈ Z, g p = U*W := by
    unfold Z U W
    rw [Finset.sum_product,Finset.sum_mul_sum]
  have hv : Estimate l V (∑ p ∈ Z \ B, g p) d := by
    refine Estimate.sum fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
    have hs := (mem_cut.mp h₁).1
    have ht := (mem_cut.mp h₂).1
    exact hP.pair hQ hs ht (lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2
      ((S.mem_below T).mpr ⟨hs,ht,h⟩)))
  have hh := he.add hv
  rw [← hZ,← Finset.sum_sdiff hB,add_comm (∑ p ∈ Z \ B,g p),sub_add_eq_sub_sub,sub_add_cancel] at hh
  exact hh

end Hilbert16.Transfer.Support
