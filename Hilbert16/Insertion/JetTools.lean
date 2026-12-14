module

public import Hilbert16.Insertion.Calibration
public import Hilbert16.Reexpansion.Operations

@[expose] public section

/-! Arbitrary mixed jets of fixed formulas at moving anchors. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {ι : Type*} {l : Filter ι} {L : Floor l}
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Paired (L : Floor l) (p q : ι → V) (k : ℕ) (f : V → E) :=
  Reexpansion.Jets L p q k (fun _ => f) (fun _ => f)

namespace Paired
variable {p q : ι → V} {k : ℕ}

theorem projection (T : V →L[ℝ] E) (h : Compared L (T ∘ p) (T ∘ q)) : Paired L p q k T := by
  cases k with
  | zero => exact h
  | succ k =>
    exact Jets.construct h (Eventually.of_forall fun _ => Eventually.of_forall fun _ => T.hasFDerivAt)
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => T.hasFDerivAt) (Jets.const T)

theorem sum {τ : Type*} {f : τ → V → E} (s : Finset τ) (h : ∀ i ∈ s, Paired L p q k (f i)) :
    Paired L p q k (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction with
  | empty => simpa using (Jets.const (D := L) (x := p) (y := q) (k := k) (0:E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem combination {τ : Type*} [Fintype τ] (a : τ → ℝ) {f : τ → V → ℝ}
    (h : ∀ j, a j ≠ 0 → Paired L p q k (f j)) : Paired L p q k (fun z => ∑ j, a j * f j z) := by
  refine sum _ fun j _ => ?_
  by_cases hj : a j = 0
  · simp only [hj,zero_mul]; exact Jets.const _
  exact (h j hj).linear (ContinuousLinearMap.mul ℝ ℝ (a j))

theorem exp {f : V → ℝ} (h : Paired L p q k f) (hm : L.Moderate (Real.exp ∘ f ∘ p)) :
    Paired L p q k (Real.exp ∘ f) := by
  have hv : Compared L (Real.exp ∘ f ∘ p) (Real.exp ∘ f ∘ q) := by
    refine ⟨hm,?_⟩
    simpa only [comp_apply,neg_sub] using (h.value.symm.error.exp_error hm).neg
  induction k with
  | zero => exact hv
  | succ k ih =>
    have ht := (ih h.lower).bilin h.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
    exact Jets.construct hv (h.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp)
      (h.2.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp) ht

end Paired
end Hilbert16.Insertion
