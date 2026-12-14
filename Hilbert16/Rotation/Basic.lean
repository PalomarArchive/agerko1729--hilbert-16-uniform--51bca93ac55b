module

public import Dulac.Dynamics.Collar
public import Dulac.Dynamics.Passage
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Hyperbolic periodic orbits and rotated fields (§§1.1 and 3.3)

The return is witnessed by analytic trajectories from a transverse
straight section. The no-early-hit condition holds on a whole local
section, uniformly for nearby initial points.
-/

namespace Hilbert16

open Dulac Set Filter Function
open scoped Topology

noncomputable section

/-- Hyperbolicity on a section, with orbits counted by image. -/
def IsHyperbolicOrbit (X : Plane → Plane) (C : Set Plane) : Prop :=
  IsPeriodicOrbit X C ∧
  ∃ (x v : Plane) (r : ℝ) (ψ : ℝ × ℝ → Plane) (τ ret : ℝ → ℝ),
    let σ := fun s : ℝ => x + s • v
    det (X (σ r)) v ≠ 0 ∧
    ret r = r ∧ AnalyticAt ℝ ret r ∧ deriv ret r ≠ 1 ∧
    C = (fun t => ψ (r,t)) '' Ico 0 (τ r) ∧
    (∀ᶠ a in 𝓝 r, Travels X σ ψ τ a ∧ ψ (a,τ a) = σ (ret a)) ∧
    (∀ᶠ p in 𝓝 (r,r), ∀ t ∈ Ioo 0 (τ p.1), ψ (p.1,t) ≠ σ p.2)

namespace Rotation

def J (z : Plane) : Plane := (-z.2,z.1)

/-- Vμ = V + μJV. -/
def rotate (X : Plane → Plane) (μ : ℝ) (z : Plane) : Plane :=
  X z + μ • J (X z)

@[simp] theorem rotate_zero (X : Plane → Plane) : rotate X 0 = X := by
  funext z
  simp [rotate]

theorem analytic_rotate {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ)
    (p : ℝ × Plane) : AnalyticAt ℝ (fun q : ℝ × Plane => rotate X q.1 q.2) p := by
  have h : AnalyticAt ℝ (fun q : ℝ × Plane => X q.2) p :=
    (ha _ (mem_univ _)).comp analyticAt_snd
  exact h.add (analyticAt_fst.smul (((analyticAt_snd.comp h).neg).prod (analyticAt_fst.comp h)))

theorem rotate_polynomial (P Q : Poly) (μ : ℝ) :
    rotate (field P Q) μ = field (P - MvPolynomial.C μ * Q) (Q + MvPolynomial.C μ * P) := by
  funext z
  ext <;> simp [rotate,field,Dulac.eval,J,sub_eq_add_neg]

theorem rotate_degree {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (μ : ℝ) :
    (P - MvPolynomial.C μ * Q).totalDegree ≤ d ∧
      (Q + MvPolynomial.C μ * P).totalDegree ≤ d := by
  open MvPolynomial in
  have hm (R : Poly) : (C μ * R).totalDegree ≤ R.totalDegree := by
    simpa using totalDegree_mul (C μ) R
  exact ⟨(totalDegree_sub _ _).trans (max_le hp ((hm Q).trans hq)),
    (totalDegree_add _ _).trans (max_le hq ((hm P).trans hp))⟩

theorem sqnorm_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun hy => hv (Prod.ext hx hy)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem det_J_pos {u : Plane} (hu : u ≠ 0) : 0 < det u (J u) := by
  simpa [det,J,pow_two] using sqnorm_pos hu

def point (x v : Plane) (r : ℝ) : Plane := x + r • v

@[simp] theorem point_zero (x v : Plane) : point x v 0 = x := by simp [point]

theorem point_injective {x v : Plane} (hv : v ≠ 0) : Injective (point x v) :=
  fun _ _ h => smul_left_injective ℝ hv (add_left_cancel h)

theorem point_analytic (x v : Plane) (r : ℝ) : AnalyticAt ℝ (point x v) r :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

def coord (x v z : Plane) :=
  ((z.1 - x.1) * v.1 + (z.2 - x.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2)

theorem coord_analytic (x v z : Plane) : AnalyticAt ℝ (coord x v) z :=
  (((analyticAt_fst.sub analyticAt_const).mul analyticAt_const).add
    ((analyticAt_snd.sub analyticAt_const).mul analyticAt_const)).mul analyticAt_const

theorem det_point (x v : Plane) (r : ℝ) : det (point x v r) v = det x v := by
  simp [det,point]
  ring

theorem point_coord {x v z : Plane} (hv : v ≠ 0) (h : det z v = det x v) :
    point x v (coord x v z) = z := by
  have hd := (sqnorm_pos hv).ne'
  unfold det at h
  apply Prod.ext <;> simp [point,coord] <;> field_simp
  · linear_combination -v.2 * h
  · linear_combination v.1 * h

theorem det_deriv {u w : ℝ → Plane} {u' w' : Plane} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => det (u s) (w s)) (det u' (w t) + det (u t) w') t := by
  refine ((hu.hasFDerivAt.fst.hasDerivAt.mul hw.hasFDerivAt.snd.hasDerivAt).sub (hu.hasFDerivAt.snd.hasDerivAt.mul hw.hasFDerivAt.fst.hasDerivAt)).congr_deriv ?_
  simp [det]
  ring

end Rotation
end
end Hilbert16
