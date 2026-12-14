module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Taylor series split by the diagonal profile weights

A degree-k multilinear coefficient is evaluated on all
ways of distributing its k arguments over the weight
spaces. No symmetry of the chosen Taylor series is
needed. This also allows an ordinary parameter space of
arbitrary dimension as a single weight-zero block.
-/

namespace Hilbert16.Interior

open Set Filter Function
open scoped Topology NNReal ENNReal

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Diagonal (n : ℕ) where
  proj : Fin (n+1) → X →L[ℝ] X
  rate : Fin (n+1) → ℤ
  decomp : ∀ x, ∑ i, proj i x = x
  orth : ∀ i j x, proj i (proj j x) = if i=j then proj j x else 0
  bound : ∀ i, ‖proj i‖ ≤ 1

namespace Diagonal

abbrev FPS := FormalMultilinearSeries ℝ X ℝ

variable {X} {n : ℕ} (D : Diagonal X n)

def orbit (x : X) (t : ℝ) := ∑ i, Real.exp ((D.rate i:ℝ)*t) • D.proj i x
def velocity (x : X) := ∑ i, (D.rate i:ℝ) • D.proj i x

theorem orbit_zero (x : X) : D.orbit x 0 = x := by simp [orbit,D.decomp]

theorem orbit_deriv (x : X) : HasDerivAt (D.orbit x) (D.velocity x) 0 := by
  unfold orbit velocity
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (D.rate i:ℝ)).exp.smul_const (D.proj i x))

theorem proj_orbit (x : X) (t : ℝ) (i : Fin (n+1)) :
    D.proj i (D.orbit x t) = Real.exp ((D.rate i:ℝ)*t) • D.proj i x := by
  simp [orbit,map_sum,D.orth,smul_ite]

def weight {k : ℕ} (v : Fin k → Fin (n+1)) := ∑ i, D.rate (v i)

def component (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) :=
  (p k).compContinuousLinearMap (fun i => D.proj (v i))

def series (p : FPS X) (g : ℤ → ℝ) : FPS X := fun k =>
  ∑ v : Fin k → Fin (n+1), g (D.weight v) • D.component p v

theorem split (p : FPS X) (k : ℕ) (x : X) :
    p k (fun _ => x) = ∑ v : Fin k → Fin (n+1), D.component p v (fun _ => x) := by
  have h := (p k).map_sum (fun (_ : Fin k) i => D.proj i x)
  simp only [D.decomp] at h
  exact h

theorem component_orbit (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) (x : X) (t : ℝ) :
    D.component p v (fun _ => D.orbit x t) =
      Real.exp ((D.weight v:ℝ)*t)*D.component p v (fun _ => x) := by
  change p k (fun i => D.proj (v i) (D.orbit x t)) = _
  simp_rw [D.proj_orbit]
  rw [(p k).map_smul_univ,smul_eq_mul,← Real.exp_sum]
  congr 2
  simp [weight,Finset.sum_mul]

def tangent (g : ℤ → ℝ) (a : ℤ) := (a:ℝ)*g a

theorem piece_deriv (p : FPS X) (g : ℤ → ℝ) (k : ℕ) (x : X) (t : ℝ) :
    HasDerivAt (fun s => D.series p g k (fun _ => D.orbit x s))
      (D.series p (tangent g) k (fun _ => D.orbit x t)) t := by
  simp only [series,sum_apply,smul_apply,smul_eq_mul,component_orbit,tangent]
  apply HasDerivAt.fun_sum
  intro v _
  refine (((((hasDerivAt_id' t).const_mul (D.weight v:ℝ)).exp.mul_const _).const_mul _).congr_deriv ?_)
  ring

theorem component_norm (p : FPS X) {k : ℕ} (v : Fin k → Fin (n+1)) :
    ‖D.component p v‖ ≤ ‖p k‖ := by
  have h := (p k).norm_compContinuousLinearMap_le (fun i => D.proj (v i))
  refine h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => D.bound _)

theorem series_norm (p : FPS X) {g : ℤ → ℝ} {C : ℝ} (h : ∀ a, |g a| ≤ C) (k : ℕ) :
    ‖D.series p g k‖ ≤ (n+1:ℝ)^k * (C*‖p k‖) := by
  have hC := (abs_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ v : Fin k → Fin (n+1), ‖g (D.weight v) • D.component p v‖ := norm_sum_le _ _
    _ ≤ ∑ _v : Fin k → Fin (n+1), C*‖p k‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (h _) (D.component_norm p v) (norm_nonneg _) hC
    _ = _ := by simp [nsmul_eq_mul]

end Diagonal
end
end Hilbert16.Interior
