module

public import Hilbert16.Datum

@[expose] public section

/-!
# Finite differential expressions (§3.1, Definition 3.2)

Vector-valued operations abbreviate finitely many scalar operations.
In bases, linear and bilinear maps are finite sums of scalar multiples
and products. Differentiation takes the full ambient derivative,
including in the parameter directions. Inversion requires a margin.
To invert h one may first add h² as a margin and multiply h by
its reciprocal. The only change of independent variables is a
surjective linear projection from an enlarged coordinate space.
-/

noncomputable section
open Set Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

inductive Expr (D : Datum P X Y) :
    {A B : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (A →L[ℝ] P × X) → (A → B) → Prop where
  | eqn : Expr D (ContinuousLinearMap.id ℝ _) D.f
  | margin (i : Fin D.dom.size) : Expr D (ContinuousLinearMap.id ℝ _) (D.dom.g i)
  | invMargin (i : Fin D.dom.size) : Expr D (ContinuousLinearMap.id ℝ _) (fun z => (D.dom.g i z)⁻¹)
  | const {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} (b : B) : Expr D π (fun _ => b)
  | var {A : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      {π : A →L[ℝ] P × X} : Expr D π id
  | linear {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {π : A →L[ℝ] P × X} {f : A → B} (u : B →L[ℝ] C) (hf : Expr D π f) :
      Expr D π (fun z => u (f z))
  | bilin {A B C T : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {π : A →L[ℝ] P × X} {f : A → B} {g : A → C} (u : B →L[ℝ] C →L[ℝ] T)
      (hf : Expr D π f) (hg : Expr D π g) : Expr D π (fun z => u (f z) (g z))
  | add {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f g : A → B} (hf : Expr D π f) (hg : Expr D π g) :
      Expr D π (fun z => f z + g z)
  | sub {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f g : A → B} (hf : Expr D π f) (hg : Expr D π g) :
      Expr D π (fun z => f z - g z)
  | diff {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f : A → B} (hf : Expr D π f) : Expr D π (fderiv ℝ f)
  | lift {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {π : A →L[ℝ] P × X} {f : A → B} (u : C →L[ℝ] A) (hu : Surjective u) (hf : Expr D π f) :
      Expr D (π.comp u) (f ∘ u)

namespace Expr

variable {A B C T : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

variable {D : Datum P X Y} {π : A →L[ℝ] P × X}

theorem analytic {f : A → B} (hf : Expr D π f) : AnalyticOnNhd ℝ f (π ⁻¹' D.dom.U) := by
  induction hf with
  | eqn => exact D.analytic
  | margin i => exact D.dom.analytic i
  | invMargin i => exact fun z hz => (D.dom.analytic i z hz).inv (D.dom.positive i z hz).ne'
  | const _ => exact fun _ _ => analyticAt_const
  | var => exact fun _ _ => analyticAt_id
  | linear u _ hf => exact fun z hz => (u.analyticAt _).comp (hf z hz)
  | bilin u _ _ hf hg => exact fun z hz => analytic_bilin u (hf z hz) (hg z hz)
  | add _ _ hf hg => exact fun z hz => (hf z hz).add (hg z hz)
  | sub _ _ hf hg => exact fun z hz => (hf z hz).sub (hg z hz)
  | diff _ hf => exact fun z hz => (hf z hz).fderiv
  | lift u _ _ hf => exact fun z hz => (hf (u z) hz).comp (u.analyticAt z)

theorem mul {f g : A → ℝ} (hf : Expr D π f) (hg : Expr D π g) :
    Expr D π (fun z => f z * g z) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem square {f : A → ℝ} (hf : Expr D π f) : Expr D π (fun z => f z ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem sum {ι : Type} (s : Finset ι) {f : ι → A → B} (hf : ∀ i, Expr D π (f i)) :
    Expr D π (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (π := π) (0 : B))
  | insert i s h ih => simpa [Finset.sum_insert h] using (hf i).add ih

theorem prod {ι : Type} (s : Finset ι) {f : ι → A → ℝ} (hf : ∀ i, Expr D π (f i)) :
    Expr D π (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (π := π) (1 : ℝ))
  | insert i s h ih => simpa [Finset.prod_insert h] using (hf i).mul ih

theorem det {f : A → (B →L[ℝ] B)} (hf : Expr D π f) :
    Expr D π (fun z => determinant (f z)) := by
  classical
  let b := Module.finBasis ℝ B
  have heq (z : A) : determinant (f z) = (LinearMap.toMatrix b b (f z).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [heq, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply sum
  intro σ
  apply mul (const _)
  apply prod
  intro i
  exact linear (LinearMap.toContinuousLinearMap (b.coord (σ i)))
    (linear (ContinuousLinearMap.apply ℝ B (b i)) hf)

theorem quad {f : A → B} (hf : Expr D π f) : Expr D π (fun z => Domain.quad (f z)) := by
  let h := linear (Domain.coords B).toContinuousLinearMap hf
  have H := bilin (innerSL ℝ) h h
  change Expr D π (fun z => inner ℝ (Domain.coords B (f z)) (Domain.coords B (f z))) at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

theorem jacobian {f : P × X → B} (hf : Expr D (ContinuousLinearMap.id ℝ _) f) : Expr D (ContinuousLinearMap.id ℝ _) (jac f) :=
  bilin (ContinuousLinearMap.compL ℝ X (P × X) B) hf.diff (const _)

theorem barrier : Expr D (ContinuousLinearMap.id ℝ _) D.rho :=
  ((const 1).add (linear (ContinuousLinearMap.snd ℝ P X) var).quad).add
    (sum Finset.univ fun i => (invMargin i).square)

end Expr
end Hilbert16.Datum
