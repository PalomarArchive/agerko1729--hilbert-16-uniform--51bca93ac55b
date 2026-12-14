module

public import Hilbert16.Elimination.Newton

@[expose] public section

/-!
# Trial tubes and working balls (Lemma 6.29)

The trial tube is convex. Only the working ball has to be
preserved by the contraction. A zero-radius working ball is
allowed, for example at a real input.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped NNReal ContDiff
namespace Hilbert16.Implicit

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]

structure Trial (f : E → E) (A : E →L[𝕜] E) (θ : ℝ≥0) (T : Set E) : Prop where
  contractive : θ < 1
  injective : Injective A
  convex : Convex ℝ T
  diff : ∀ y ∈ T, DifferentiableAt 𝕜 f y
  error : ∀ y ∈ T, ‖ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f y)‖ ≤ θ

namespace Trial
variable {f : E → E} {A : E →L[𝕜] E} {θ : ℝ≥0} {T : Set E}
  (H : Trial f A θ T) {x y : E} {r : ℝ}
include H

theorem gap : 0 < 1-(θ:ℝ) := sub_pos.mpr H.contractive

theorem contraction (hx : x ∈ T) (hy : y ∈ T) :
    dist (x - A (f x)) (y - A (f y)) ≤ θ * dist x y := by
  have hd (v) (hv : v ∈ T) : HasFDerivAt (fun u => u - A (f u))
      (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)) v :=
    (hasFDerivAt_id v).sub (A.hasFDerivAt.comp v (H.diff _ hv).hasFDerivAt)
  rw [dist_eq_norm,dist_eq_norm]
  exact H.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hd v hv).hasFDerivWithinAt) H.error hy hx

theorem distance (hx : x ∈ T) (hy : y ∈ T) :
    dist x y ≤ ‖A‖ / (1-θ) * ‖f x - f y‖ := by
  have h := H.contraction hx hy
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm,← map_sub] at h
  rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ H.gap]
  linarith [norm_sub_norm_le (x-y) (A (f x - f y)), A.le_opNorm (f x - f y)]

theorem injOn : InjOn f T := by
  intro x hx y hy he
  have h := H.distance hx hy
  simpa [he] using h

theorem linear (hx : x ∈ T) (v : E) :
    ‖v‖ ≤ ‖A‖ / (1-θ) * ‖fderiv 𝕜 f x v‖ := by
  have h := (ContinuousLinearMap.le_opNorm
    (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f x)) v).trans
      (mul_le_mul_of_nonneg_right (H.error _ hx) (norm_nonneg _))
  change ‖v - A (fderiv 𝕜 f x v)‖ ≤ _ at h
  rw [div_mul_eq_mul_div,le_div_iff₀ H.gap]
  linarith [norm_sub_norm_le v (A (fderiv 𝕜 f x v)), A.le_opNorm (fderiv 𝕜 f x v)]

theorem inverse [FiniteDimensional 𝕜 E] (hx : x ∈ T) :
    ∃ e : E ≃L[𝕜] E, (e : E →L[𝕜] E) = fderiv 𝕜 f x ∧
      ‖(e.symm : E →L[𝕜] E)‖ ≤ ‖A‖ / (1-θ) := by
  let φ := (fderiv 𝕜 f x).toLinearMap
  have hk : φ.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv => by
    have hh := H.linear hx v
    change fderiv 𝕜 f x v = 0 at hv
    simpa [hv] using hh
  have hi := LinearMap.ker_eq_bot.mp hk
  let e := (LinearEquiv.ofBijective φ ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨e,rfl,ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) H.gap.le) fun v => ?_⟩
  have h := H.linear hx (e.symm v)
  change ‖e.symm v‖ ≤ _ * ‖e (e.symm v)‖ at h
  rwa [e.apply_symm_apply] at h

theorem solve [CompleteSpace E] (hr : 0 ≤ r) (hb : closedBall x r ⊆ T)
    (hc : ‖A (f x)‖ ≤ (1-θ)*r) :
    ∃ y ∈ closedBall x r, f y = 0 ∧ ∀ z ∈ T, f z = 0 → z = y := by
  let S := closedBall x r
  let g := fun y => y - A (f y)
  have hx : x ∈ S := mem_closedBall_self hr
  have he : dist (g x) x = ‖A (f x)‖ := by simp [g]
  have hm : MapsTo g S S := by
    intro y hy
    have h₁ : dist (g y) (g x) ≤ θ*r := (H.contraction (hb hy) (hb hx)).trans
      (mul_le_mul_of_nonneg_left hy θ.coe_nonneg)
    change dist (g y) x ≤ r
    linarith [dist_triangle (g y) (g x) x]
  have ht : ContractingWith θ (hm.restrict g S S) :=
    ⟨H.contractive,LipschitzWith.of_dist_le_mul fun a b => H.contraction (hb a.property) (hb b.property)⟩
  obtain ⟨y,hy,hfix,_⟩ := ht.exists_fixedPoint' isClosed_closedBall.isComplete hm hx (edist_ne_top _ _)
  have hf : f y = 0 := H.injective (by rw [map_zero]; exact sub_eq_self.mp hfix)
  exact ⟨y,hy,hf,fun z hz he => H.injOn hz (hb hy) (he.trans hf.symm)⟩

end Trial
end Hilbert16.Implicit
