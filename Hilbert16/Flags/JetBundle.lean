module

public import Hilbert16.Flags.FamilyAverage

@[expose] public section

/-! Compact parameter families have the joint order of
smoothness of their entries, in the uniform norm. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
open scoped Classical

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}

set_option synthInstance.maxSize 512

def act (D : C(S,E × F →L[ℝ] G)) : E →L[ℝ] C(S,G) :=
  let M : E →ₗ[ℝ] C(S,G) :=
    { toFun v := ⟨fun t => D t (v,0),by fun_prop⟩
      map_add' v w := by
        ext t; change D t (v+w,0) = D t (v,0)+D t (w,0)
        rw [← map_add]; simp
      map_smul' c v := by
        ext t; change D t (c • v,0) = c • D t (v,0)
        rw [← map_smul]; simp }
  M.mkContinuous ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
    change ‖D t (v,0)‖ ≤ _
    simpa using (D t).le_of_opNorm_le (D.norm_coe_le_norm t) (v,0))

lemma norm_act (D : C(S,E × F →L[ℝ] G)) : ‖act S D‖ ≤ ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖D t (v,0)‖ ≤ _
  simpa using (D t).le_of_opNorm_le (D.norm_coe_le_norm t) (v,0)

local instance : NormedAddCommGroup C(S,E × F →L[ℝ] G) := inferInstance
local instance : NormedSpace ℝ C(S,E × F →L[ℝ] G) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] C(S,G)) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] C(S,G)) := inferInstance
def swapDiff : C(S,E × F →L[ℝ] G) →L[ℝ] (E →L[ℝ] C(S,G)) :=
  let L : C(S,E × F →L[ℝ] G) →ₗ[ℝ] (E →L[ℝ] C(S,G)) :=
    { toFun := act S
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  LinearMap.mkContinuous L 1 (fun D => by rw [one_mul]; exact norm_act (E := E) (G := G) S D)

lemma norm_swapDiff : ‖swapDiff (E := E) (G := G) S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun D => by rw [one_mul]; exact norm_act (E := E) (G := G) S D)

lemma smooth_bundle_zero (hf : ∀ t ∈ S,ContDiffAt ℝ 0 f (a,t)) : ContDiffAt ℝ 0 (bundle S f) a := by
  refine contDiffAt_zero.mpr ⟨{x | ∀ t ∈ S,ContDiffAt ℝ 0 f (x,t)},?_,fun x hx => ?_⟩
  · exact uniform S (P := fun x t => ContDiffAt ℝ 0 f (x,t)) (fun t ht => (hf t ht).eventually (by simp))
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr fun ε he => ?_)
  filter_upwards [uniform S (P := fun x t => ContDiffAt ℝ 0 f (x,t)) (fun t ht => (hx t ht).eventually (by simp)),
    near S (fun t ht => (hx t ht).continuousAt) (half_pos he)] with y hy hb
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  change ‖bundle S f y t - bundle S f x t‖ ≤ _
  rw [apply S (fun t ht => (hy t ht).continuousAt),apply S (fun t ht => (hx t ht).continuousAt)]
  exact hb _ t.property

theorem smooth_bundle_order (k : ℕ) (hf : ∀ t ∈ S, ContDiffAt ℝ k f (a,t)) :
    ContDiffAt ℝ k (bundle S f) a := by
  induction k generalizing G with
  | zero => exact smooth_bundle_zero S hf
  | succ k ih =>
    rw [Nat.cast_succ] at hf ⊢
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨diff S f,⟨{x | ∀ t ∈ S,ContDiffAt ℝ 1 f (x,t)},?_,
      fun _ h => derivative S h⟩,?_⟩
    · exact uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) fun t ht =>
        ((hf t ht).of_le (le_add_of_nonneg_left (by positivity))).eventually (by simp)
    change ContDiffAt ℝ k (swapDiff S ∘ bundle S (fderiv ℝ f)) a
    exact (swapDiff S).contDiff.contDiffAt.comp a (ih (fun t ht => (hf t ht).fderiv_right le_rfl))


end Hilbert16.Transfer.CompactJet
