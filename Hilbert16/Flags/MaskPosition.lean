module

public import Hilbert16.Flags.MaskFormula

@[expose] public section

/-! Changing the input map on a negligible set of indices
has no effect on the fixed germ estimates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]

variable {x' : ι → X} {M : Masks l}

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Orders.shift (h : Orders l U a n x f) (he : x =ᶠ[l] x') : Orders l U a n x' f := by
  refine ⟨?_,fun k hk => (h.bound k hk).congr (he.mono fun i hi => congrArg (iteratedFDeriv ℝ k (f i)) hi)⟩
  filter_upwards [he,h.smooth] with i he hi
  rw [← he]; exact hi

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
theorem Masks.Pair.shift (h : M.Pair n x f q) (he : x =ᶠ[l] x') : M.Pair n x' f q := by
  obtain ⟨a,ha,h⟩ := h
  have ht : (x ∘ Prod.fst) =ᶠ[M.test] (x' ∘ Prod.fst) := M.fst.eventually he
  exact ⟨a,ha,h.live.shift ht,h.frozen.shift ht,h.gap.shift ht⟩

theorem Masks.Formula.shift (h : M.Formula x f q) (he : x =ᶠ[l] x') : M.Formula x' f q := by
  refine ⟨fun n => (h.pair n).shift he,?_,?_⟩
  · filter_upwards [he,h.hol] with i he hi
    rw [← he]; exact hi
  filter_upwards [he,h.agree] with i he hi
  change q i (x' i) = f i (x' i)
  rw [← he]; exact hi


end Hilbert16.Flags.Response
