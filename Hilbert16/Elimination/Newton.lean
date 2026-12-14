module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# A fixed inverse on a root ball (§§6.34, 7.3, 8.3)

The iteration uses one approximate inverse for the whole ball.
The image radius and displacement depend on the inverse norm,
while the contraction constant is fixed to one half.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped NNReal ContDiff

namespace Hilbert16.Elimination

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Newton map is v ↦ v - A (f v - p). -/
structure Newton (f : E → E) (A : E →L[𝕜] E) (x : E) (r : ℝ) : Prop where
  positive : 0 < r
  injective : Injective A
  diff : ∀ v ∈ closedBall x r, DifferentiableAt 𝕜 f v
  error : ∀ v ∈ closedBall x r,
    ‖ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)‖ ≤ 1/2

namespace Newton
variable {f : E → E} {A : E →L[𝕜] E} {x y z p : E} {r : ℝ} (h : Newton f A x r)

include h in
theorem linear_bound (hy : y ∈ closedBall x r) (v : E) :
    ‖v‖ ≤ 2 * ‖A (fderiv 𝕜 f y v)‖ := by
  have he := (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f y)) v).trans
    (mul_le_mul_of_nonneg_right (h.error _ hy) (norm_nonneg _))
  change ‖v - A (fderiv 𝕜 f y v)‖ ≤ _ at he
  linarith [norm_sub_norm_le v (A (fderiv 𝕜 f y v))]

include h in
theorem regular [FiniteDimensional 𝕜 E] (hy : y ∈ closedBall x r) :
    (fderiv 𝕜 f y).IsInvertible := by
  let φ := (fderiv 𝕜 f y).toLinearMap
  have hk : φ.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv => by
    have hh := h.linear_bound hy v
    change fderiv 𝕜 f y v = 0 at hv
    simpa [hv] using hh
  have hb := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  exact ⟨(LinearEquiv.ofBijective φ ⟨LinearMap.ker_eq_bot.mp hk,hb⟩).toContinuousLinearEquiv,rfl⟩

def step (A : E →L[𝕜] E) (f : E → E) (p y : E) := y - A (f y - p)

variable [NormedSpace ℝ E]
include h

theorem contraction (p : E) (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    dist (step A f p y) (step A f p z) ≤ 1/2 * dist y z := by
  have hd (v) (hv : v ∈ closedBall x r) : HasFDerivAt (step A f p)
      (ContinuousLinearMap.id 𝕜 E - A.comp (fderiv 𝕜 f v)) v :=
    (hasFDerivAt_id v).sub (A.hasFDerivAt.comp v ((h.diff _ hv).hasFDerivAt.sub_const p))
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hd v hv).hasFDerivWithinAt) h.error hz hy

theorem distance (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    dist y z ≤ 2 * ‖A (f y - f z)‖ := by
  have hh := h.contraction (f z) hy hz
  simp only [step,sub_self,map_zero,sub_zero,dist_eq_norm,sub_right_comm y] at hh
  rw [dist_eq_norm]
  linarith [norm_sub_norm_le (y-z) (A (f y - f z))]

theorem injOn : InjOn f (closedBall x r) := by
  intro y hy z hz he
  have hh := h.distance hy hz
  simpa [he] using hh

theorem solve [CompleteSpace E] (hs : ‖A (p - f x)‖ < r/2) :
    ∃ y ∈ ball x r, f y = p ∧ dist y x ≤ 2 * ‖A (p - f x)‖ := by
  let S := closedBall x r
  let T := step A f p
  have hc : x ∈ S := mem_closedBall_self h.positive.le
  have he : dist (T x) x = ‖A (p-f x)‖ := by
    simp only [T,step,dist_eq_norm,sub_sub_cancel_left,map_sub,neg_sub]
  have hm : MapsTo T S S := by
    intro y hy
    change dist (T y) x ≤ r
    have h₁ := h.contraction p hy hc
    change dist (T y) (T x) ≤ 1/2 * dist y x at h₁
    have h₂ : dist y x ≤ r := hy
    linarith [dist_triangle (T y) (T x) x]
  have hct : ContractingWith (1/2:ℝ≥0) (hm.restrict T S S) :=
    ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a b => h.contraction p a.property b.property⟩
  obtain ⟨y,hy,hfix,_⟩ := hct.exists_fixedPoint' isClosed_closedBall.isComplete hm hc (edist_ne_top _ _)
  have hf : f y = p := by
    change y - A (f y-p) = y at hfix
    apply sub_eq_zero.mp
    apply h.injective
    rw [map_zero]
    exact sub_eq_self.mp hfix
  have hh := h.distance hy hc
  rw [hf] at hh
  exact ⟨y,mem_ball.mpr (by linarith),hf,hh⟩

end Newton
end Hilbert16.Elimination
