module

public import Hilbert16.Flags.Crossing
public import Hilbert16.Flags.Trim

@[expose] public section

/-! Removing negative children with formally vanishing arrays. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Expansion
variable {X Y : Type} {n q : ℕ}
  (x y : X → Point n Y) (W : X → ℂ)
  {D E : Tree n Y (q+1)} {J : Set Y} {l : Filter X}

lemma crossingError_trim (d : ℝ) :
    crossingError x y W D.trim d = crossingError x y W D d + ∑ t ∈ (D.support.cut d).filter (fun t => t < 0), crossingTerm y W D t := by
  change D.trim.root ∘ x - ∑ t ∈ D.trim.support.cut d,crossingTerm y W D.trim t =
    D.root ∘ x - ∑ t ∈ D.support.cut d,crossingTerm y W D t + _
  rw [Tree.trim_root,show D.trim.support = D.support.upper from rfl,Support.upper_cut]
  have he : (∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), crossingTerm y W D.trim t) =
      ∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), crossingTerm y W D t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold crossingTerm
    rcases (Finset.mem_filter.mp ht).2.eq_or_lt with rfl | hp
    · rw [Tree.trim_center,Tree.trim_root]
    rw [Tree.trim_next_pos _ hp]
  rw [he,← Finset.sum_filter_add_sum_filter_not (D.support.cut d) (fun t => 0 ≤ t)]
  simp only [not_le,sub_add_eq_sub_sub,sub_add_cancel]


variable {x y W}
theorem Crossing.trim (h : Crossing x y W l D)
    (hz : ∀ t ∈ D.support.set,t < 0 → ∀ d,Estimate l (fun z => (W z).re) (crossingTerm y W D t) d) :
    Crossing x y W l D.trim := by
  intro d
  change Estimate _ _ (crossingError x y W D.trim d) d
  rw [crossingError_trim]
  exact (h d).add (Estimate.sum fun _ ht =>
    hz _ (Support.mem_cut.mp (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2 _)


end Hilbert16.Transfer.Tree
