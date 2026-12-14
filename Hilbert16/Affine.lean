module

public import Hilbert16.Rescale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# No limit cycles in degree at most one

Proposition 3.11. Averaging an affine periodic solution over a period
yields an equilibrium. Nontrivial dilations about this point give distinct
periodic orbits in every neighbourhood of the original orbit.
-/

open Dulac Set Filter Topology MeasureTheory

namespace Hilbert16

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem affine_periodic_average (A : E →L[ℝ] E) (b : E) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t, HasDerivAt γ (A (γ t) + b) t) (hT : 0 < T) (hp : Function.Periodic γ T) :
    A (T⁻¹ • ∫ t in 0..T, γ t) + b = 0 := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hA : IntervalIntegrable (fun t => A (γ t)) volume 0 T :=
    (A.continuous.comp hc).intervalIntegrable _ _
  have h : (∫ t in 0..T, A (γ t) + b) = γ T - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
      (hA.add intervalIntegrable_const)
  have hp' : γ T = γ 0 := by simpa only [zero_add] using hp 0
  rw [hp', sub_self, intervalIntegral.integral_add hA intervalIntegrable_const,
    A.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero] at h
  simpa only [map_smul, smul_add, inv_smul_smul₀ hT.ne', smul_zero] using
    congrArg (fun x => T⁻¹ • x) h

/-- The averaging and dilation proof of Proposition 3.11 works in any
real Banach space. -/
theorem affineField_no_cycles (A : E →L[ℝ] E) (b : E) :
    limitCycles (fun x => A x + b) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro C ⟨horb, U, hU, hCU, hiso⟩
  have hC := horb.isCompact
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨s, t, hst⟩, heq⟩ := show IsPeriodicOrbit _ C from horb
  let a := T⁻¹ • ∫ t in 0..T, γ t
  have ha : A a + b = 0 := affine_periodic_average A b hγ hT hp
  have hne : ∃ z ∈ C, z ≠ a := by
    by_cases h : γ s = a
    · exact ⟨γ t, heq ▸ mem_range_self t, fun h' => hst (h.trans h'.symm)⟩
    · exact ⟨γ s, heq ▸ mem_range_self s, h⟩
  obtain ⟨w, hw, hw'⟩ := hne
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn ⟨w, hw⟩
    (show ContinuousOn (fun x : E => ‖x - a‖) C by fun_prop)
  have hpos : 0 < ‖z - a‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hw')).trans_le (hmax hw)
  let g : ℝ → E → E := fun c x => a + c • (x - a)
  have hgU : ∀ᶠ c in 𝓝 (1 : ℝ), ∀ x ∈ C, g c x ∈ U := by
    apply hC.eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun p : ℝ × E => g p.1 p.2) := by unfold g; fun_prop
    exact hc.continuousAt.eventually (hU.mem_nhds (by simpa [g] using hCU hx))
  obtain ⟨c, hc, hsub⟩ := ((show ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c from self_mem_nhdsWithin).and
    (hgU.filter_mono nhdsWithin_le_nhds)).exists
  have hc' : 0 < c := zero_lt_one.trans hc
  have hi : Function.Injective (g c) := fun _ _ he =>
    sub_left_injective ((smul_right_injective E hc'.ne') (add_left_cancel he))
  have ho : IsPeriodicOrbit (fun x => A x + b) (g c '' C) := by
    refine horb.image_of_deriv hi.injOn fun η t _ hη => ?_
    have hη' := ((hη.sub_const a).const_smul c).const_add a
    refine hη'.congr_deriv ?_
    change c • (A (η t) + b) = A (a + c • (η t - a)) + b
    rw [map_add, map_smul A c, map_sub, eq_neg_of_add_eq_zero_left ha, sub_neg_eq_add]
    abel
  have he := hiso _ ho (image_subset_iff.mpr hsub)
  have hz' : g c z ∈ C := he ▸ mem_image_of_mem _ hz
  have hle : ‖g c z - a‖ ≤ ‖z - a‖ := hmax hz'
  rw [show g c z - a = c • (z - a) by simp [g], norm_smul, Real.norm_of_nonneg hc'.le] at hle
  exact (lt_mul_of_one_lt_left hpos hc).not_ge hle

/-- A polynomial of total degree at most one evaluates to an affine function. -/
lemma eval_degree_one (P : Poly) (hP : P.totalDegree ≤ 1) :
    ∃ L : Plane →L[ℝ] ℝ, ∀ z, eval P z = L z + eval P 0 := by
  let L : Plane →L[ℝ] ℝ :=
    (eval P (1, 0) - eval P 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (eval P (0, 1) - eval P 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨L, fun z => ?_⟩
  change eval P z = (eval P (1, 0) - eval P 0) * z.1 +
    (eval P (0, 1) - eval P 0) * z.2 + eval P 0
  simp only [eval_plane_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := (MvPolynomial.le_totalDegree hu).trans hP
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  have h' : u 0 = 0 ∧ u 1 = 0 ∨ u 0 = 1 ∧ u 1 = 0 ∨ u 0 = 0 ∧ u 1 = 1 := by omega
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> simp [h₀, h₁]

/-- Proposition 3.11 in the polynomial model used for the main theorem. -/
theorem affine_no_cycles {P Q : Poly} (hp : P.totalDegree ≤ 1) (hq : Q.totalDegree ≤ 1) :
    limitCycles (field P Q) = ∅ := by
  obtain ⟨L, hL⟩ := eval_degree_one P hp
  obtain ⟨M, hM⟩ := eval_degree_one Q hq
  have he : field P Q = fun z => (L.prod M) z + (eval P 0, eval Q 0) :=
    funext fun z => Prod.ext (hL z) (hM z)
  rw [he]
  exact affineField_no_cycles _ _

end

end Hilbert16
