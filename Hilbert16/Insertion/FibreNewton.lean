module

public import Hilbert16.Insertion.WorkspaceFibre

@[expose] public section

/-! Newton in the directions of a right inverse that annihilate
the projection onto the original variables. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.Workspace
open Elimination Box Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {f g : W.Inputs → E} {x : W.Inputs} {j : E →L[ℝ] W.Inputs}

def vary (x : W.Inputs) (j : E →L[ℝ] W.Inputs) (y : E) := x + j y

omit [FiniteDimensional ℝ E] in
theorem varies {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hj : ‖j‖ * r^k ≤ 1) (hz : ∀ y, W.original (j y) = 0)
    {y : E} (hy : y ∈ closedBall 0 (r^(k+(k+1)))) : W.vary x j y ∈ W.fibre x (r^(k+1)) := by
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,vary,add_sub_cancel_left]
    rw [mem_closedBall,dist_zero_right,pow_add] at hy
    exact (j.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_left (pow_nonneg hr _) hj))
  change W.original (x+j y) = _
  rw [map_add,hz,add_zero]

omit [FiniteDimensional ℝ E] in
theorem newton {r M : ℝ} {k : ℕ} (hr : 0 < r) (hp : 0 ≤ M) (ht : (1+M)*r ≤ 1/2)
    (hj : ‖j‖ * r^k ≤ 1) (hz : ∀ y, W.original (j y) = 0)
    (hv : (fderiv ℝ f x).comp j = ContinuousLinearMap.id ℝ E)
    (hd : ∀ y ∈ W.fibre x (r^(k+1)), DifferentiableAt ℝ (fderiv ℝ f) y ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M)
    (ha : ∀ y ∈ W.fibre x (r^(k+1)), DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^(k+1)) :
    Newton (g ∘ W.vary x j) (ContinuousLinearMap.id ℝ E) 0 (r^(k+(k+1))) := by
  have hx : x ∈ W.fibre x (r^(k+1)) := ⟨mem_closedBall_self (by positivity),rfl⟩
  have he y (hy : y ∈ closedBall 0 (r^(k+(k+1)))) : HasFDerivAt (g ∘ W.vary x j)
      ((fderiv ℝ g (W.vary x j y)).comp j) y :=
    (ha _ (W.varies hr.le hj hz hy)).1.hasFDerivAt.comp y (j.hasFDerivAt.const_add x)
  refine ⟨by positivity,injective_id,fun y hy => (he y hy).differentiableAt,fun y hy => ?_⟩
  let z := W.vary x j y
  have hu := W.varies (x := x) hr.le hj hz hy
  have hb := (W.convex x _).norm_image_sub_le_of_norm_fderiv_le (fun _ h => (hd _ h).1)
    (fun _ h => (hd _ h).2) hx hu
  have hs : ‖fderiv ℝ g z - fderiv ℝ f x‖ ≤ (1+M)*r^(k+1) := by
    rw [add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f z) _).trans (add_le_add (ha _ hu).2 (hb.trans ?_))
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hu.1) hp
  rw [ContinuousLinearMap.id_comp,(he _ hy).fderiv,← hv,norm_sub_rev,← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ ‖fderiv ℝ g z - fderiv ℝ f x‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1+M)*r^(k+1)*‖j‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = (1+M)*r*(‖j‖*r^k) := by rw [pow_succ]; ring
    _ ≤ (1+M)*r := mul_le_of_le_one_right (by positivity) hj
    _ ≤ _ := ht
end Hilbert16.Insertion.Workspace
