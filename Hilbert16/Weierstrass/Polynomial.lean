module

public import Hilbert16.Weierstrass.Sequence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# Local inversion of multiplication by a monic polynomial

At a series starting in degree `m`, the first `m` coefficients of
the derivative determine the variations of the polynomial by a
triangular system. The tail uniquely determines the variation of
the unit. This makes the Banach inverse function theorem applicable.
-/

open Function Filter
open scoped Topology

noncomputable section

namespace Hilbert16.Weierstrass

abbrev Coeffs (m : ℕ) := Fin m → ℝ

def combo (m : ℕ) (u : B) : Coeffs m →L[ℝ] B :=
  ∑ i : Fin m, (ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).smulRight (shift i u)

theorem combo_apply (m : ℕ) (u : B) (c : Coeffs m) :
    combo m u c = ∑ i : Fin m, c i • shift i u := by simp [combo]

def head (m : ℕ) : B →L[ℝ] Coeffs m :=
  ContinuousLinearMap.pi (fun i => BoundedContinuousFunction.evalCLM ℝ (i : ℕ))

@[simp] theorem head_shift (m : ℕ) (u : B) : head m (shift m u) = 0 := by
  ext i
  change shift m u i = 0
  simp [i.isLt.not_ge]

theorem head_combo_bijective (m : ℕ) (u : B) (hu : u 0 ≠ 0) :
    Bijective ((head m).comp (combo m u)) := by
  let H := (head m).comp (combo m u)
  have hi : Injective H := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    ext i
    change c i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := congrFun hc i
      change BoundedContinuousFunction.evalCLM ℝ (i : ℕ) (combo m u c) = 0 at he
      rw [combo_apply, map_sum, Finset.sum_eq_single i] at he
      · simpa [hu] using he
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · simp [ih j h]
        · simp [show ¬ (j : ℕ) ≤ i from h.not_ge]
      · simp
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := H.toLinearMap)).mp hi⟩

/-- Multiplication by the monic degree `m` polynomial. -/
def multiply (m : ℕ) (z : Coeffs m × B) : B :=
  shift m z.2 + ∑ i : Fin m, z.1 i • shift i z.2

@[simp] theorem multiply_zero (m : ℕ) (u : B) : multiply m (0,u) = shift m u := by
  simp [multiply]

def differential (m : ℕ) (u : B) : Coeffs m × B →L[ℝ] B :=
  (shift m).comp (ContinuousLinearMap.snd ℝ _ _) + (combo m u).comp (ContinuousLinearMap.fst ℝ _ _)

theorem differential_bijective (m : ℕ) (u : B) (hu : u 0 ≠ 0) :
    Bijective (differential m u) := by
  obtain ⟨hi, hs⟩ := head_combo_bijective m u hu
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨c,v⟩ he
    change shift m v + combo m u c = 0 at he
    have hc : c = 0 := by
      apply hi
      simpa using congrArg (head m) he
    subst c
    simp only [map_zero, add_zero] at he
    have hv : v = 0 := by simpa using congrArg (drop m) he
    rw [hv]; rfl
  · intro v
    obtain ⟨c, hc⟩ := hs (head m v)
    let b := v - combo m u c
    have hb : ∀ i < m, b i = 0 := by
      intro i hi
      exact sub_eq_zero.mpr (congrFun hc ⟨i, hi⟩).symm
    refine ⟨(c,drop m b), ?_⟩
    change shift m (drop m b) + combo m u c = v
    rw [shift_drop m b hb]; exact sub_add_cancel ..

theorem analyticAt_multiply (m : ℕ) (z : Coeffs m × B) : AnalyticAt ℝ (multiply m) z := by
  unfold multiply
  refine (((shift m).analyticAt _).comp analyticAt_snd).add
    (Finset.analyticAt_fun_sum _ fun i _ => ?_)
  exact (((ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst).smul
    (((shift i).analyticAt _).comp analyticAt_snd)

theorem hasFDerivAt_multiply (m : ℕ) (u : B) :
    HasFDerivAt (multiply m) (differential m u) (0,u) := by
  let p := fun i : Fin m => (ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Coeffs m) B)
  let s := fun i : ℕ => (shift i).comp (ContinuousLinearMap.snd ℝ (Coeffs m) B)
  have ht : ∀ i : Fin m, HasFDerivAt (fun z : Coeffs m × B => z.1 i • shift i z.2)
      ((p i).smulRight (shift i u)) (0,u) := by
    intro i
    have h := ((p i).hasFDerivAt (x := (0,u))).smul ((s i).hasFDerivAt)
    rw [show p i (0,u) = 0 from rfl, zero_smul, zero_add] at h
    exact h
  have hd := ((s m).hasFDerivAt (x := (0,u))).add (HasFDerivAt.fun_sum
    (u := Finset.univ) (fun i _ => ht i))
  have he : s m + ∑ i : Fin m, (p i).smulRight (shift i u) = differential m u := by
    apply ContinuousLinearMap.ext
    intro z
    simp [s, p, differential, combo_apply]
  rw [he] at hd
  exact hd

/-- Near a nonzero coefficient sequence, solve multiplication by a
monic polynomial analytically for the coefficients and the unit. -/
theorem invert_multiply (v : B) (hv : v ≠ 0) :
    ∃ (m : ℕ) (F : B → Coeffs m × B), AnalyticAt ℝ F v ∧ (F v).1 = 0 ∧
      (F v).2 0 ≠ 0 ∧ ∀ᶠ w in 𝓝 v, multiply m (F w) = w := by
  classical
  have hex : ∃ n, v n ≠ 0 := by
    by_contra! h
    exact hv (BoundedContinuousFunction.ext h)
  let m := Nat.find hex
  let u := drop m v
  have hu : u 0 ≠ 0 := by simpa [u] using Nat.find_spec hex
  have he : multiply m (0,u) = v :=
    (multiply_zero _ _).trans (shift_drop _ _ (fun i hi => not_not.mp (Nat.find_min hex hi)))
  have hb := differential_bijective m u hu
  let d := ContinuousLinearEquiv.ofBijective (differential m u)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt (multiply m) (d : Coeffs m × B →L[ℝ] B) (0,u) :=
    hasFDerivAt_multiply m u
  have hc : ContDiffAt ℝ ⊤ (multiply m) (0,u) := (analyticAt_multiply m (0,u)).contDiffAt
  have hs := hc.hasStrictFDerivAt' hd top_ne_bot
  let F := hc.localInverse hd top_ne_bot
  have hF : F v = (0,u) := he ▸ hc.localInverse_apply_image hd top_ne_bot
  refine ⟨m, F, ?_, by rw [hF], by rw [hF]; exact hu, ?_⟩
  · rw [← he]
    exact (hc.to_localInverse hd top_ne_bot).analyticAt
  · rw [← he]
    exact hs.eventually_right_inverse

end Hilbert16.Weierstrass
