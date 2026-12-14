module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Hilbert16.Flags.ShrinkingTest
public import Hilbert16.Flags.Complexify

@[expose] public section

/-! Coordinatewise analytic interpolation of a tuple
of ordinary variables. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
open Complexify
variable {ι : Type} [Fintype ι] {n : ℕ}

structure Request (ι : Type) (n : ℕ) where
  place : ℂ
  target : ι → ℂ
  center : ι → ℝ
  jets : Fin (n+2) → ι → ℝ

namespace Request
variable (Q : Request ι n) (y : ι → ℝ) (c : ℝ)

def taylor (i : ι) := (Q.center i : ℂ) + ∑ j : Fin (n+2),
  TrialSegment.divided (j.val+1) Q.place.im • (I^(j.val+1) * (Q.jets j i : ℂ))

def close (C : ℝ) := ‖Q.target-Q.taylor‖ ≤ C*|Q.place.im|^(n+3)

def scalar (i : ι) : Adjusted n where
  center := Q.place.re
  limit := y i
  offset := Q.center i - y i
  jetRate := c
  valueRate := 1
  jets j := Q.jets j i
  height := Q.place.im
  target := Q.target i

def path (k : ℕ) (z : ℂ) (i : ι) := (Q.scalar y c i).line k z

lemma accurate {C : ℝ} (hc : c ≠ 0) (h : Q.close C) (i : ι) : (Q.scalar y c i).precise C := by
  rw [Adjusted.precise,(Q.scalar y c i).toData.taylor_eq hc]
  simp only [scalar,add_sub_cancel]
  exact (norm_le_pi_norm (Q.target-Q.taylor) i).trans h

theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (Q.path y c k) z :=
  AnalyticAt.pi fun i => (Q.scalar y c i).analytic k z

omit [Fintype ι] in
theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (Q.path y c k) (Q.path y c (k+1) z) z :=
  hasDerivAt_pi.mpr fun i => (Q.scalar y c i).deriv k z

omit [Fintype ι] in
lemma symmetric (k : ℕ) (z : ℂ) : Q.path y c k (conj z) = conj ∘ Q.path y c k z :=
  funext fun i => (Q.scalar y c i).symmetric k z

omit [Fintype ι] in
lemma first : Q.path y c 0 Q.place.re = lift Q.center := by
  funext i
  simpa only [path,scalar,Complexify.lift,add_sub_cancel] using (Q.scalar y c i).anchor

omit [Fintype ι] in
lemma jet (hc : c ≠ 0) (k : Fin n) : Q.path y c (k.val+1) Q.place.re = lift (Q.jets (k.castAdd 2)) :=
  funext fun i => (Q.scalar y c i).prescribed hc k

omit [Fintype ι] in
theorem speed (hc : c ≠ 0) (hn : 0 < n) : HasDerivAt (Q.path y c 0) (lift (Q.jets 0)) (↑Q.place.re:ℂ) := by
  have he : Q.path y c 1 Q.place.re = lift (Q.jets 0) := Q.jet y c hc ⟨0,hn⟩
  rw [← he]
  exact Q.deriv y c 0 _

theorem hits {C : ℝ} (hc : c ≠ 0) (h : Q.close C) : Q.path y c 0 Q.place = Q.target := by
  funext i
  have ht := (Q.scalar y c i).hits (Q.accurate y c hc h i)
  change (Q.scalar y c i).line 0 (point Q.place.re Q.place.im) = Q.target i at ht
  rwa [point,Complex.re_add_im] at ht

end Request
end Hilbert16.Flags.Gaussian


