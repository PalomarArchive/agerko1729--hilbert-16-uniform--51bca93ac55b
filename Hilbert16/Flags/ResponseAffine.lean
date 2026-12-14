module

public import Hilbert16.Flags.ResponseGrowth

@[expose] public section

/-! On a compact ordinary range it suffices to estimate the
value of an affine trial, with no restriction on its origin. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

namespace Orders
include hu

theorem compact [CompleteSpace Y] {K : Set X} (hK : IsCompact K) {g : X → Y}
    (h : AnalyticOnNhd ℝ g K) (ht : ∀ᶠ i in l,x i ∈ K) :
    Orders l U 0 n x (fun _ => g) := by
  refine ⟨ht.mono fun _ hi => (h _ hi).contDiffAt,fun k _ => ?_⟩
  have hg : ContinuousOn (iteratedFDeriv ℝ k g) K :=
    fun _ hw => ((h _ hw).contDiffAt.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg
  exact Rate.bounded hu (ht.mono fun _ hi => hB _ hi)

theorem affine {g : ι → Y} (L : X →L[ℝ] Y) (h : Rate l U 0 (fun i => g i + L (x i))) :
    Orders l U 0 n x (fun i w => g i + L w) := by
  refine ⟨.of_forall fun _ => contDiffAt_const.add L.contDiff.contDiffAt,fun k _ => ?_⟩
  cases k with
  | zero => exact h.of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])
  | succ k =>
    have ht : Orders l U 0 k x (fun _ _ => L) := const (Rate.const hu L)
    refine (ht.bound k le_rfl).of_le (.of_forall fun i => ?_)
    have he : fderiv ℝ (fun w => g i + L w) = fun _ => L :=
      funext fun w => (L.hasFDerivAt.const_add (g i)).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
end Orders

end Hilbert16.Flags.Response
