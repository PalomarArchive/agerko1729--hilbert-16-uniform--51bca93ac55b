module

public import Hilbert16.Insertion.View

@[expose] public section

/-! Finite-dimensional coordinates suffice to bound all derivatives
of a field and to clear a varying linear form. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : Filter V}

theorem Core.sum {I : Type} {u : I → V → E} {s : Finset I} (h : ∀ i ∈ s, Core l (u i)) :
    Core l (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Core.const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Core.of_components {f : V → E} (h : ∀ a : E →L[ℝ] ℝ, Core l (a ∘ f)) : Core l f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, b.repr (f z) i • b i := funext fun _ => (b.sum_repr _).symm
  rw [he]
  exact sum fun i _ => (h (b.coord i).toContinuousLinearMap).smul (const (b i))

variable {D : Chart} {L : HitFloor} {R : Subring (V → ℝ)} {p : D.box.X × D.box.Y → V}
  {A : D.box.X × D.box.Y → E →L[ℝ] ℝ} {f : D.box.X × D.box.Y → E}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Cleared.contract (h : ∀ u, Cleared R L p (fun z => A z u))
    (hf : ∀ a : E →L[ℝ] ℝ, Cleared R L p (a ∘ f)) : Cleared R L p (fun z => A z (f z)) := by
  let b := Module.finBasis ℝ E
  let term := fun i z => (b.coord i) (f z) * A z (b i)
  have he : Cleared R L p (∑ i, term i) := (ring R L p).sum_mem fun i _ =>
    (hf (b.coord i).toContinuousLinearMap).mul (h (b i))
  refine he.congr (Eventually.of_forall fun z => ?_)
  rw [Finset.sum_apply]
  change (∑ i, b.repr (f z) i • A z (b i)) = _
  simp only [← map_smul,← map_sum,b.sum_repr]

end Hilbert16.Insertion
