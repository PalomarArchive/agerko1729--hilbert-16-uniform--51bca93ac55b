module

public import Hilbert16.Insertion.Channels

@[expose] public section

/-! Linear and polynomial operations on transfer readings. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}


namespace reads
variable {f g : C.box.Scalar}

theorem of_mem (h : f ∈ initialRing C) : reads C f := ⟨_,h,.rfl⟩

theorem regular (h : C.weights.Regular f) : reads C f := of_mem (regular_ring C h)

theorem member (h : f ∈ R.ring C) : reads C f R := ⟨_,h,.rfl⟩

theorem of_regular (h : C.weights.Regular f) : reads C f R := member (R.regular C h)

theorem congr (h : reads C f R) (he : f =ᶠ[atHits C] g) : reads C g R := by
  obtain ⟨u,hu,he'⟩ := h
  exact ⟨u,hu,he'.trans he⟩

theorem add (h : reads C f R) (k : reads C g R) : reads C (f+g) R := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  exact ⟨_,(R.ring C).add_mem hu hv,he.add hf⟩

theorem mul (h : reads C f R) (k : reads C g R) : reads C (f*g) R := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hf⟩ := k
  exact ⟨_,(R.ring C).mul_mem hu hv,he.mul hf⟩

theorem sum {ι : Type} (s : Finset ι) {u : ι → C.box.Scalar} (h : ∀ i, reads C (u i) R) :
    reads C (∑ i ∈ s, u i) R := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using member (R.ring C).zero_mem
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end reads

namespace Reads
variable {f g : C.box.X × C.box.Y → X} {u : C.box.X × C.box.Y → Y}

omit [FiniteDimensional ℝ X] in
theorem const (c : X) : Reads C (fun _ => c) R := fun p => reads.of_regular (R := R) (C.weights.regular_const (p c))

omit [FiniteDimensional ℝ X] in
theorem congr (h : Reads C f R) (he : f =ᶠ[atHits C] g) : Reads C g R :=
  fun p => (h p).congr (he.fun_comp p)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem linear (h : Reads C f R) (L : X →L[ℝ] Y) : Reads C (L ∘ f) R :=
  fun p => h (p.comp L)

omit [FiniteDimensional ℝ X] in
theorem add (h : Reads C f R) (k : Reads C g R) : Reads C (f+g) R :=
  fun p => ((h p).add (k p)).congr (Eventually.of_forall fun _ => (map_add p _ _).symm)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem prod (h : Reads C f R) (k : Reads C u R) : Reads C (fun x => (f x,u x)) R := by
  refine ((h.linear (ContinuousLinearMap.inl ℝ X Y)).add (k.linear (ContinuousLinearMap.inr ℝ X Y))).congr ?_
  exact Eventually.of_forall fun _ => Prod.ext (add_zero _) (zero_add _)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem bilin (h : Reads C f R) (k : Reads C u R) (L : X →L[ℝ] Y →L[ℝ] Z) :
    Reads C (fun x => L (f x) (u x)) R := by
  intro p
  let b := Module.finBasis ℝ X
  have he := reads.sum Finset.univ fun i => (h (b.coord i).toContinuousLinearMap).mul (k (p.comp (L (b i))))
  refine he.congr (Eventually.of_forall fun w => ?_)
  let M := p.comp ((ContinuousLinearMap.apply ℝ Z (u w)).comp L)
  simp only [Finset.sum_apply]
  change (∑ i, b.repr (f w) i • M (b i)) = M (f w)
  simp only [← map_smul,← map_sum,b.sum_repr]

omit [FiniteDimensional ℝ Y] in
theorem clm {F : C.box.X × C.box.Y → X →L[ℝ] Y} (h : ∀ v, Reads C (fun w => F w v) R) : Reads C F R := by
  intro p
  let b := Module.finBasis ℝ X
  let R := fun i => ContinuousLinearMap.smulRightL ℝ X Y (b.coord i).toContinuousLinearMap
  refine (reads.sum Finset.univ fun i => h (b i) (p.comp (R i))).congr (Eventually.of_forall fun w => ?_)
  have he : (∑ i, R i (F w (b i))) = F w := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change (∑ i, b.repr v i • F w (b i)) = F w v
    simp only [← map_smul,← map_sum,b.sum_repr]
  simp only [Finset.sum_apply,comp_apply,ContinuousLinearMap.comp_apply,← map_sum,he]

end Reads
end Hilbert16.Interior.Bridge
