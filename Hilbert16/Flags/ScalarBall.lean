module

public import Hilbert16.Flags.SmoothTrials

@[expose] public section

/-! Pointwise Newton estimate with a prescribed search radius.
The detailed rate of the residual can be used after solving. -/

noncomputable section
open Function Filter Set Topology Metric
open scoped NNReal
namespace Hilbert16.Flags.discs
variable {K : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} {R : ℝ}

theorem bounded_solve (h : Implicit.Trial K A (1/2) (closedBall 0 R))
    (hr : 2*‖A (K 0)‖ ≤ R) :
    ‖nearestZero K‖ ≤ 2*‖A (K 0)‖ ∧ K (nearestZero K) = 0 ∧
      ∀ t,‖t‖ ≤ R → K t = 0 → t = nearestZero K := by
  have he : ‖A (K 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖A (K 0)‖) := by
    change _ ≤ (1-1/2)*_;linarith
  obtain ⟨t,ht,hz,hu⟩ := h.solve (by positivity) (closedBall_subset_closedBall hr) he
  have ht' := mem_closedBall_zero_iff.mp ht
  have hu' : ∀ w,‖w‖ ≤ R → K w = 0 → w = t := fun w hw => hu w (mem_closedBall_zero_iff.mpr hw)
  rw [nearestZero_eq (ht'.trans hr) hz hu']
  exact ⟨ht',hz,hu'⟩

end Hilbert16.Flags.discs
