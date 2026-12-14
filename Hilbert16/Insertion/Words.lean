module

public import Hilbert16.Insertion.Channels

@[expose] public section

/-! Directional derivatives of analytic functions at independent arguments. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}

variable {f : X → Y} {x : X}

omit [FiniteDimensional ℝ X] in
theorem analytic_directions (hf : AnalyticAt ℝ f x) (l : List X) : AnalyticAt ℝ (directions f l) x := by
  induction l with
  | nil => exact hf
  | cons v l h => exact ((ContinuousLinearMap.apply ℝ Y v).analyticAt _).comp h.fderiv

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem directions_append (f : X → Y) (l m : List X) :
    directions (directions f m) l = directions f (l ++ m) := by
  induction l with
  | nil => rfl
  | cons v l h => simp only [List.cons_append,directions,h]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem directions_linear (p : Y →L[ℝ] Z) (l : List X) (hf : AnalyticAt ℝ f x) :
    directions (p ∘ f) l x = p (directions f l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : directions (p ∘ f) l =ᶠ[𝓝 x] p ∘ directions f l := hf.eventually_analyticAt.mono fun _ h => ih h
    have hd := (p.hasFDerivAt.comp x (analytic_directions hf l).differentiableAt.hasFDerivAt).fderiv
    simp only [directions,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
theorem directions_pull (p : Z →L[ℝ] X) (l : List Z) {x : Z} (hf : AnalyticAt ℝ f (p x)) :
    directions (f ∘ p) l x = directions f (l.map p) (p x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : directions (f ∘ p) l =ᶠ[𝓝 x] directions f (l.map p) ∘ p :=
      (p.continuous.continuousAt.eventually hf.eventually_analyticAt).mono fun _ h => ih h
    have hd := ((analytic_directions hf (l.map p)).differentiableAt.hasFDerivAt.comp x p.hasFDerivAt).fderiv
    simp only [directions,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply,List.map_cons]

theorem directions_next (l : List X) (v : X) (hf : AnalyticAt ℝ f x) :
    directions (fderiv ℝ f) l x v = directions f (l ++ [v]) x := by
  rw [← directions_append]
  exact (directions_linear (ContinuousLinearMap.apply ℝ Y v) l hf.fderiv).symm

theorem directions_exp (l : List ℝ) (x : ℝ) : directions Real.exp l x = l.prod * Real.exp x := by
  induction l generalizing x with
  | nil => simp [directions]
  | cons v l ih =>
    have he : directions Real.exp l = fun u => l.prod * Real.exp u := funext ih
    simp only [directions,he,((Real.hasDerivAt_exp x).const_mul l.prod).hasFDerivAt.fderiv,List.prod_cons]
    change v * (l.prod * Real.exp x) = _
    ring

end Hilbert16.Interior.Bridge
