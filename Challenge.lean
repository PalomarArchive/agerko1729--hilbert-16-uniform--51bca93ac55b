module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Degree-uniform bound in the language of ordinary differential equations

This statement depends only on Mathlib. The objects counted are subsets
of the whole plane. Degree, the period, and isolation are explicit.
-/

namespace Hilbert16.ODE

/-- A geometric periodic orbit of the polynomial vector field. -/
def Orbit (P Q : MvPolynomial (Fin 2) ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ,
    (∀ t, HasDerivAt γ
      (MvPolynomial.eval ![(γ t).1, (γ t).2] P, MvPolynomial.eval ![(γ t).1, (γ t).2] Q) t) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, γ (t + T) = γ t) ∧
    (∃ a b : ℝ, γ a ≠ γ b) ∧ Set.range γ = S

/-- Isolation excludes other whole periodic orbits in some neighbourhood. -/
def LimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  Orbit P Q S ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ S ⊆ U ∧
    ∀ S', Orbit P Q S' → S' ⊆ U → S' = S

/-- One finite bound simultaneously for all fields of each degree at most `d`. -/
def Uniform : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
    P.totalDegree ≤ d → Q.totalDegree ≤ d →
      {S : Set (ℝ × ℝ) | LimitCycle P Q S}.encard ≤ B

/-- A finite upper bound on the number of limit cycles, depending only on the degree. -/
theorem degree_uniform : Uniform := by
  sorry

end Hilbert16.ODE
