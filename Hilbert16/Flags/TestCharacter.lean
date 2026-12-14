module

public import Hilbert16.Flags.UniqueExpansion
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

/-! A separating monomial character in each finite dimension. -/

noncomputable section
open Filter Function Asymptotics Topology
namespace Hilbert16.Flags.Generated

def testScales (n : ℕ) (i : Fin n) (x : ℝ) : ℂ := ↑(x^(n-i.val) : ℝ)

theorem separated_test (n : ℕ) : Separated (testScales n) atTop where
  grows i := tendsto_pow_atTop (by omega : n-i.val ≠ 0)
  apart i j h := isLittleO_pow_pow_atTop_of_lt (by omega : n-j.val < n-i.val)

def testCharacter (K : Type*) [RCLike K] (n : ℕ) : Character n ℝ K where
  toFun a t := (‖character (testScales n) a t‖ : K)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem test_small (K : Type*) [RCLike K] (n : ℕ) (a : Exponent n) (ha : 0 < a) :
    Tendsto (testCharacter K n (.ofAdd a)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun t => ‖(‖character (testScales n) (.ofAdd a) t‖ : K)‖) atTop (𝓝 0)
  simpa using tendsto_zero_iff_norm_tendsto_zero.mp ((separated_test n).small a ha)

variable {K E P I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [NormedSpace ℝ E]
  [Fintype P] [Fintype I] {b : E} {F : P → Space E I K → K} {n : ℕ}

theorem Expansion.independent (T S : Expansion b F) (A : Generators n P I) :
    T.array A = S.array A :=
  (T.evaluation A (testCharacter K n) (test_small K n)).unique
    (S.evaluation A (testCharacter K n) (test_small K n)) (.of_forall fun _ => .rfl)

end Hilbert16.Flags.Generated
