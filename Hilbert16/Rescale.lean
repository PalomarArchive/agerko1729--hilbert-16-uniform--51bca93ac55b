module

public import Dulac.Geometry.Compactification
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

/-!
# Moving a finite collection of limit cycles into a fixed square

Theorem 3.16, Step 2. We take the open unit ball in the product norm as
the square, so the coordinate change is a dilation about the origin.
-/

open Set Dulac

namespace Hilbert16

noncomputable section

lemma eval_plane_monomial (u : Fin 2 →₀ ℕ) (c : ℝ) (z : Plane) :
    eval (MvPolynomial.monomial u c) z = c * (z.1 ^ u 0 * z.2 ^ u 1) := by
  unfold eval
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rfl

lemma eval_plane_sum (P : Poly) (z : Plane) :
    eval P z = ∑ u ∈ P.support, P.coeff u * (z.1 ^ u 0 * z.2 ^ u 1) := by
  conv_lhs => rw [P.as_sum]
  unfold eval
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => eval_plane_monomial _ _ _

/-- The component of the transformed field in coordinates `z = R • x`. -/
def rescalePoly (R : ℝ) (P : Poly) : Poly :=
  ∑ u ∈ P.support, MvPolynomial.monomial u (R⁻¹ * P.coeff u * (R ^ u 0 * R ^ u 1))

theorem totalDegree_rescalePoly (R : ℝ) (P : Poly) :
    (rescalePoly R P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_finsetSum_le fun u hu =>
    (MvPolynomial.totalDegree_monomial_le u _).trans (MvPolynomial.le_totalDegree hu)

theorem eval_rescalePoly (R : ℝ) (P : Poly) (z : Plane) :
    eval (rescalePoly R P) z = R⁻¹ * eval P (R • z) := by
  rw [eval_plane_sum P, Finset.mul_sum]
  unfold rescalePoly eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change eval _ z = R⁻¹ * (P.coeff u * ((R * z.1) ^ u 0 * (R * z.2) ^ u 1))
  rw [eval_plane_monomial, mul_pow, mul_pow]
  ring

theorem field_rescalePoly (R : ℝ) (P Q : Poly) (z : Plane) :
    field (rescalePoly R P) (rescalePoly R Q) z = R⁻¹ • field P Q (R • z) :=
  Prod.ext (eval_rescalePoly R P z) (eval_rescalePoly R Q z)

private theorem rescale_orbit {X Y : Plane → Plane} {C : Set Plane} {r : ℝ}
    (hr : r ≠ 0) (h : ∀ z, Y (r • z) = r • X z) (hc : IsPeriodicOrbit X C) :
    IsPeriodicOrbit Y ((fun z => r • z) '' C) := by
  refine hc.image_of_deriv (smul_right_injective Plane hr).injOn fun γ t _ ht => ?_
  rw [h]
  exact ht.const_smul r

theorem rescale_cycle {P Q : Poly} {C : Set Plane} {R : ℝ} (hR : R ≠ 0)
    (hc : IsLimitCycle (field P Q) C) :
    IsLimitCycle (field (rescalePoly R P) (rescalePoly R Q)) ((fun z => R⁻¹ • z) '' C) := by
  let X := field P Q
  let Y := field (rescalePoly R P) (rescalePoly R Q)
  have h₁ (z : Plane) : Y (R⁻¹ • z) = R⁻¹ • X z := by
    simp [X, Y, field_rescalePoly, hR]
  have h₂ (z : Plane) : X (R • z) = R • Y z := by
    simp [X, Y, field_rescalePoly, hR]
  obtain ⟨hc, U, hU, hs, hi⟩ := hc
  refine ⟨rescale_orbit (inv_ne_zero hR) h₁ hc, (fun z => R • z) ⁻¹' U,
    hU.preimage (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa [hR] using hs hz
  · intro D hD hDU
    have he : (fun z => R • z) '' D = C :=
      hi _ (rescale_orbit hR h₂ hD) (image_subset_iff.mpr hDU)
    rw [← he, image_image]
    simp [hR]

/-- The scaled field has at least the selected number of distinct limit
cycles in the open unit square, without increasing the degree. -/
theorem rescale {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (s : Finset (Set Plane)) (hs : ∀ C ∈ s, IsLimitCycle (field P Q) C) :
    ∃ P' Q' : Poly, P'.totalDegree ≤ d ∧ Q'.totalDegree ≤ d ∧
      ∃ t : Finset (Set Plane), s.card = t.card ∧
        ∀ C ∈ t, IsLimitCycle (field P' Q') C ∧ C ⊆ Metric.ball 0 1 := by
  classical
  have hc : IsCompact (⋃ C ∈ s, C) := s.isCompact_biUnion fun C hC => (hs C hC).1.isCompact
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hc.isBounded
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let g : Plane → Plane := fun z => R⁻¹ • z
  have hg : Function.Injective g := smul_right_injective Plane (inv_ne_zero hR.ne')
  refine ⟨rescalePoly R P, rescalePoly R Q, (totalDegree_rescalePoly R P).trans hp,
    (totalDegree_rescalePoly R Q).trans hq, s.image (image g),
    (s.card_image_of_injective hg.image_injective).symm, ?_⟩
  intro D hD
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  refine ⟨rescale_cycle hR.ne' (hs C hC), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ < r := mem_ball_zero_iff.mp (hr (mem_iUnion₂.mpr ⟨C, hC, hz⟩))
  apply mem_ball_zero_iff.mpr
  change ‖R⁻¹ • z‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
  exact hz'.trans_le (le_max_right _ _)

end

end Hilbert16
