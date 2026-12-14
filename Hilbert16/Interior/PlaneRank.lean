module

public import Hilbert16.Interior.PlaneTests

@[expose] public section

/-! # Detecting the full-rank locus of a planar projection -/

noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry.PlaneTests
open TangentDirections GlobalGraph

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def fullTest (F : P × X → Y) (u w : P × X → Plane) (B : Y →L[ℝ] X) : Option Label → P × X → ℝ
  | none => fun z => Domain.quad (fun j : MinorIndex X (Y × Plane) => minor (combined F u) (columns j) z)
  | some i => PlaneTests.test F u w B i

variable {F : P × X → Y} {u w : P × X → Plane} {B : Y →L[ℝ] X} {p : P} {x : X} {z : P × X}

theorem analytic_fullTest (hF : AnalyticAt ℝ F z) (hu : AnalyticAt ℝ u z)
    (hw : AnalyticAt ℝ w z) (b : Option Label) : AnalyticAt ℝ (fullTest F u w B b) z := by
  rcases b with _|b
  · exact (Domain.analytic_quad _).comp (analyticAt_pi_iff.mpr fun j => analytic_minor (hF.prod hu))
  exact analytic hF hu hw b

theorem fullTest_zero (hF : AnalyticAt ℝ F (p,x)) (hu : AnalyticAt ℝ u (p,x)) :
    fullTest F u w B none (p,x) = 0 ↔ ¬ Surjective ((fderiv ℝ (slice F p) x).prod
      (fderiv ℝ (slice u p) x)) := by
  let A := jac (combined F u) (p,x)
  have ha : A = (fderiv ℝ (slice F p) x).prod (fderiv ℝ (slice u p) x) := by
    have h : AnalyticAt ℝ (combined F u) (p,x) := hF.prod hu
    unfold A
    rw [jac_eq h]
    exact combined_deriv (hF.comp (analyticAt_const.prod analyticAt_id))
      (hu.comp (analyticAt_const.prod analyticAt_id))
  let g := fun j : MinorIndex X (Y × Plane) => determinant (A.comp (columns j))
  rw [← ha]
  change Domain.quad g = 0 ↔ ¬ Surjective A
  rw [show Domain.quad g = 0 ↔ g = 0 by simp [Domain.quad]]
  constructor
  · intro he hs
    obtain ⟨i,hi⟩ := exists_columns_bijective hs
    exact (determinant_ne_zero _).mpr hi (congrFun he i)
  intro hs
  funext i
  by_contra hn
  have h := ((determinant_ne_zero _).mp hn).2
  exact hs fun y => by obtain ⟨v,hv⟩ := h y; exact ⟨columns i v,hv⟩

end Hilbert16.Geometry.PlaneTests
