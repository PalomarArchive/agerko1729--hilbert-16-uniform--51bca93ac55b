module

public import Hilbert16.Flags.ResponseGrowth
public import Hilbert16.Reexpansion.Jets

@[expose] public section

/-! Bounds on the norms of multilinear derivatives
and the recursive derivative presentation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)

theorem Orders.deriv (h : Orders l U a (n+1) x f) : Orders l U a n x (derivative f) := by
  refine ⟨h.smooth.mono fun _ hi => hi.fderiv_right (by simp),fun k hk => ?_⟩
  refine (h.bound (k+1) (Nat.succ_le_succ hk)).of_le (.of_forall fun _ => ?_)
  exact (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) ..).le

theorem Orders.first (h : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i)) (hf : Rate l U a (read f x))
    (hg : ∀ k,n=k+1 → Orders l U a k x (derivative f)) : Orders l U a n x f := by
  refine ⟨h,fun k hk => ?_⟩
  cases k with
  | zero => exact hf.of_le (.of_forall fun i => by rw [norm_iteratedFDeriv_zero])
  | succ k =>
    have ht := (hg (n-1) (by omega)).bound k (by omega)
    exact ht.of_le (.of_forall fun _ => (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) ..).ge)

theorem near_smooth (h : ∀ᶠ i in l,ContDiffAt ℝ (↑(n+1):WithTop ℕ∞) (f i) (x i)) : Near l x f :=
  h.mono fun _ h => (h.eventually (by simp)).mono fun _ ht => ht.differentiableAt (by simp)

theorem difference_deriv {h : ι → X → Y} (hf : Near l x f) (hh : Near l x h) :
    Agrees l x (derivative (f-h)) (derivative f - derivative h) := by
  filter_upwards [hf,hh] with i hf hh
  filter_upwards [hf,hh] with w hf hh
  exact fderiv_sub hf hh


end Hilbert16.Flags.Response
