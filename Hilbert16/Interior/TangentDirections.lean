module

public import Hilbert16.Datum
public import Hilbert16.Minor
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Analytic tangent directions for regular equation loci

Cramer's rule gives polynomial expressions with no inverse
determinant. They extend analytically to boundary points where
the rank may drop.
-/

noncomputable section
open Set Function Module
namespace Hilbert16.TangentDirections

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def solve (A : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y :=
  let b := finBasis ℝ Y
  b.equivFun.symm.toLinearMap.comp
    ((Matrix.cramer (LinearMap.toMatrix b b A.toLinearMap)).comp b.equivFun.toLinearMap)

theorem cramer (A : Y →L[ℝ] Y) (y : Y) : A (solve A y) = determinant A • y := by
  let b := finBasis ℝ Y
  let M := LinearMap.toMatrix b b A.toLinearMap
  have he : b.equivFun (solve A y) = Matrix.cramer M (b.equivFun y) :=
    b.equivFun.apply_symm_apply _
  apply b.equivFun.injective
  rw [map_smul]
  have hm : M.det = determinant A := LinearMap.det_toMatrix b _
  rw [← hm,← Matrix.mulVec_cramer,← he]
  exact (LinearMap.toMatrix_mulVec_repr b b A.toLinearMap _).symm

theorem analytic_solve (z : (Y →L[ℝ] Y) × Y) : AnalyticAt ℝ (fun w => solve w.1 w.2) z := by
  let b := finBasis ℝ Y
  let c := b.equivFun.symm.toContinuousLinearEquiv
  have h : AnalyticAt ℝ (fun w : (Y →L[ℝ] Y) × Y =>
      Matrix.cramer (LinearMap.toMatrix b b w.1.toLinearMap) (b.equivFun w.2)) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    simp_rw [Matrix.cramer_apply,Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro j _
    let q := LinearMap.toContinuousLinearMap (b.coord (σ j))
    simp_rw [Matrix.updateCol_apply,LinearMap.toMatrix_apply]
    by_cases hj : j = i
    · subst j
      simp only [↓reduceIte]
      exact (q.analyticAt _).comp (analyticAt_snd (𝕜 := ℝ) (p := z))
    simp only [hj,↓reduceIte]
    exact (q.analyticAt _).comp (((ContinuousLinearMap.apply ℝ Y (b j)).analyticAt _).comp (analyticAt_fst (𝕜 := ℝ) (p := z)))
  exact (c.toContinuousLinearMap.analyticAt _).comp h

def tangent (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) : X →ₗ[ℝ] X :=
  determinant (A.comp B) • LinearMap.id -
    B.toLinearMap.comp ((solve (A.comp B)).comp A.toLinearMap)

omit [FiniteDimensional ℝ X] in
theorem tangent_eq (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (u : X) :
    tangent A B u = determinant (A.comp B) • u - B (solve (A.comp B) (A u)) := rfl

omit [FiniteDimensional ℝ X] in
theorem null (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (u : X) : A (tangent A B u) = 0 := by
  rw [tangent_eq,map_sub,map_smul]
  exact sub_eq_zero.mpr (cramer (A.comp B) (A u)).symm

omit [FiniteDimensional ℝ X] in
theorem on_ker {A : X →L[ℝ] Y} (B : Y →L[ℝ] X) {u : X} (hu : A u = 0) :
    tangent A B u = determinant (A.comp B) • u := by simp [tangent_eq,hu]

theorem expansion {A : X →L[ℝ] Y} {B : Y →L[ℝ] X} {u : X} (hu : A u = 0)
    (hd : determinant (A.comp B) ≠ 0) : u = ∑ i, ((finBasis ℝ X).repr u i /
      determinant (A.comp B)) • tangent A B (finBasis ℝ X i) := by
  simp only [div_eq_inv_mul,mul_smul,← Finset.smul_sum,← map_smul,← map_sum,
    Basis.sum_repr]
  rw [map_smul,on_ker B hu,inv_smul_smul₀ hd]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ X] in
theorem analytic_tangent {A : E → X →L[ℝ] Y} {z : E} (h : AnalyticAt ℝ A z)
    (B : Y →L[ℝ] X) (u : X) : AnalyticAt ℝ (fun w => tangent (A w) B u) z := by
  have hc : AnalyticAt ℝ (fun w => (A w).comp B) z :=
    analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y) h analyticAt_const
  have ha : AnalyticAt ℝ (fun w => A w u) z := ((ContinuousLinearMap.apply ℝ Y u).analyticAt _).comp h
  have hv := (analytic_solve ((A z).comp B,A z u)).comp_of_eq (hc.prod ha) rfl
  change AnalyticAt ℝ (fun w => solve ((A w).comp B) (A w u)) z at hv
  have hd : AnalyticAt ℝ (fun w => determinant ((A w).comp B) • u) z :=
    ((analytic_determinant ((A z).comp B)).comp_of_eq hc rfl).smul analyticAt_const
  rw [show (fun w => tangent (A w) B u) = (fun w => determinant ((A w).comp B) • u) -
    (fun w => B (solve ((A w).comp B) (A w u))) from funext fun w => tangent_eq _ _ _]
  exact hd.sub ((B.analyticAt _).comp hv)

end Hilbert16.TangentDirections
