module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Linearization of a cyclic mismatch (Proposition 13.46)

There are k+1 cuts. This convention includes the one-link case.
Invertibility follows by transporting a kernel vector once around
the cycle, without expanding a determinant.
-/

open Set Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Cyclic

noncomputable section

abbrev Rows (k : ℕ) := Fin (k+1) → ℝ

variable {k : ℕ}

private theorem last_eq (h : Fin k → ℝ) (x : Rows k)
    (he : ∀ i : Fin k, x i.succ = h i * x i.castSucc) :
    x (Fin.last k) = (∏ i, h i) * x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he' := ih (fun i => h i.castSucc) (fun i => x i.castSucc) (fun i => he i.castSucc)
    have he'' := he (Fin.last k)
    rw [Fin.prod_univ_castSucc]
    change x (Fin.last (k+1)) = _ at he''
    rw [he'',he']
    change _ * (_ * x 0) = _ * _ * x 0
    ac_rfl

theorem kernel_zero (h x : Rows k) (hp : ∏ i, h i ≠ 1)
    (he : ∀ i, x (finRotate (k+1) i) = h i * x i) : x = 0 := by
  have he' (i : Fin k) : x i.succ = h i.castSucc * x i.castSucc := by
    have hh : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simpa only [hh] using he i.castSucc
  have hz : x 0 = 0 := by
    have H := he (Fin.last k)
    rw [finRotate_last,last_eq _ x he'] at H
    by_contra hn
    apply hp
    apply mul_right_cancel₀ hn
    rw [one_mul,Fin.prod_univ_castSucc,mul_comm _ (h (Fin.last k)),mul_assoc]
    exact H.symm
  funext i
  change x i = 0
  induction i using Fin.induction with
  | zero => exact hz
  | succ i ih => rw [he',ih,mul_zero]

def mismatch (H : Fin (k+1) → ℝ → ℝ) (r : Rows k) (i : Fin (k+1)) :=
  H i (r i) - r (finRotate (k+1) i)

variable {H : Fin (k+1) → ℝ → ℝ}

theorem zero (h₀ : ∀ i, H i 0 = 0) : mismatch H 0 = 0 := by
  ext; simp [mismatch,h₀]

theorem analytic (ha : ∀ i, AnalyticAt ℝ (H i) 0) : AnalyticAt ℝ (mismatch H) 0 := by
  let pr := fun i : Fin (k+1) => (ContinuousLinearMap.proj i : Rows k →L[ℝ] ℝ)
  exact analyticAt_pi_iff.mpr fun i =>
    ((ha i).comp_of_eq ((pr i).analyticAt _) rfl).sub ((pr _).analyticAt _)

theorem derivative (ha : ∀ i, AnalyticAt ℝ (H i) 0) (x : Rows k) (i : Fin (k+1)) :
    fderiv ℝ (mismatch H) 0 x i = deriv (H i) 0 * x i - x (finRotate (k+1) i) := by
  let pr := fun i : Fin (k+1) => (ContinuousLinearMap.proj i : Rows k →L[ℝ] ℝ)
  have hl := (pr i).hasFDerivAt.comp 0 (analytic ha).differentiableAt.hasFDerivAt
  have hr := (((ha i).differentiableAt.hasDerivAt.hasFDerivAt.comp (0:Rows k)
    (pr i).hasFDerivAt).sub (pr (finRotate (k+1) i)).hasFDerivAt)
  have he := congrArg (fun L : Rows k →L[ℝ] ℝ => L x) (hl.unique hr)
  simpa [pr,mul_comm] using he

theorem bijective (ha : ∀ i, AnalyticAt ℝ (H i) 0) (hp : ∏ i, deriv (H i) 0 ≠ 1) :
    Bijective (fderiv ℝ (mismatch H) 0) := by
  let L := fderiv ℝ (mismatch H) 0
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply kernel_zero _ x hp
    intro i
    have he := derivative ha x i
    change L x i = _ at he
    rw [hx] at he
    exact (sub_eq_zero.mp he.symm).symm
  exact ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

theorem isolated (ha : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 0)
    (hp : ∏ i, deriv (H i) 0 ≠ 1) : ∀ᶠ r in 𝓝 (0:Rows k), mismatch H r = 0 → r = 0 := by
  let L := fderiv ℝ (mismatch H) 0
  let e := (LinearEquiv.ofBijective L.toLinearMap (bijective ha hp)).toContinuousLinearEquiv
  have hf : HasFDerivAt (mismatch H) (e : Rows k →L[ℝ] Rows k) 0 :=
    (analytic ha).differentiableAt.hasFDerivAt
  have he := ((analytic ha).contDiffAt (n := 1)).hasStrictFDerivAt' hf one_ne_zero
  have h := he.eventually_left_inverse
  filter_upwards [h] with r hr hz
  rw [← hr,hz]
  simpa only [zero h₀] using h.self_of_nhds

end
end Hilbert16.Cyclic
