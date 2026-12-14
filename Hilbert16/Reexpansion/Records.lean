module

public import Hilbert16.Reexpansion.Stability

@[expose] public section

/-!
# Errors with the old outputs held fixed (§§8.5, 8.27)

The estimate applies also to derivatives of the compensated
record. There is no size condition on either location at
which the chart or its records are evaluated.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination
variable {E F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {l : Filter ι} {D : Floor l} {k : ℕ}

section
variable {x y : ι → X} {A B : ι → X → Block E}

theorem left_jets (h : Jets D x y k A B) :
    Jets D x y k (fun i => left ∘ A i) (fun i => left ∘ B i) :=
  (Jets.const (ContinuousLinearMap.fst ℝ E ℝ)).clmComp
    (h.clmComp (Jets.const (ContinuousLinearMap.inl ℝ E ℝ)))

theorem tangent_jets [CompleteSpace E] (h : Jets D x y k A B)
    (hu : ∀ᶠ i in l, IsUnit (left (A i (x i)))) (ho : D.Moderate (old ∘ read A x)) :
    (∀ᶠ i in l, IsUnit (left (B i (y i)))) ∧
      Jets D x y k (fun i => tangent ∘ A i) (fun i => tangent ∘ B i) := by
  obtain ⟨hv,hi⟩ := (left_jets h).stability hu ho
  let U := ContinuousLinearMap.fst ℝ E ℝ
  let e : E × ℝ := (0,1)
  let V := ContinuousLinearMap.inl ℝ E ℝ
  have hb := (h.linear (ContinuousLinearMap.apply ℝ (E × ℝ) e)).linear U
  have hd := ((hi.bilin hb (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).neg.linear V).add (Jets.const e)
  have he (T : Block E) : V (- old T (U (T e))) + e = tangent T := by
    simp [V,U,e,tangent]
  exact ⟨hv,hd.congr (Eventually.of_forall fun i => Eventually.of_forall fun z => he (A i z))
    (Eventually.of_forall fun i => Eventually.of_forall fun z => he (B i z))⟩

end

variable [CompleteSpace E] {x y : ι → E × ℝ}
  {P Q : ι → E × ℝ → E × ℝ} {R S : ι → E × ℝ → F}

theorem record_jets (h : Jets D x y k (derivative P) (derivative Q))
    (hr : Jets D x y k (derivative R) (derivative S))
    (hu : ∀ᶠ i in l, IsUnit (left (fderiv ℝ (P i) (x i))))
    (ho : D.Moderate (old ∘ read (derivative P) x)) :
    Jets D x y k (fun i => record (P i) (R i)) (fun i => record (Q i) (S i)) :=
  hr.bilin (tangent_jets h hu ho).2 (ContinuousLinearMap.id ℝ ((E × ℝ) →L[ℝ] F))

theorem record_small (h : Compared D (read (derivative P) x) (read (derivative Q) y))
    (hr : Compared D (read (derivative R) x) (read (derivative S) y))
    (hu : ∀ᶠ i in l, IsUnit (left (fderiv ℝ (P i) (x i))))
    (ho : D.Moderate (old ∘ read (derivative P) x))
    (he : D.Negligible (fun i => record (P i) (R i) (x i))) :
    D.Negligible (fun i => record (Q i) (S i) (y i)) := by
  have ht := (record_jets (k := 0) h hr hu ho).value.symm.error
  exact (ht.add he).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

end Hilbert16.Reexpansion.Schur
