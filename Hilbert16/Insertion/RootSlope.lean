module

public import Hilbert16.Insertion.AxisSlope

@[expose] public section

/-! A mixed derivative bound on a regular Newton graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set V} {f : V × E → E} {A : E →L[ℝ] E} {x : E} {r : ℝ}

theorem slope_root (H : RootBox U f A x r) {p : V} (hp : p ∈ U) :
    ‖fderiv ℝ H.root p‖ ≤ 2 * ‖A‖ * ‖fderiv ℝ f (p,H.root p)‖ := by
  let y := H.root p
  let K := fderiv ℝ f (p,y)
  let J := fderiv ℝ H.root p
  have hy := Metric.ball_subset_closedBall (H.spec hp).1
  have hk : HasFDerivAt f K (p,y) := (H.analytic _ hp _ hy).differentiableAt.hasFDerivAt
  have hj : HasFDerivAt H.root J p := (H.analytic_root _ hp).differentiableAt.hasFDerivAt
  have hh : (fun _ : V => (0:E)) =ᶠ[𝓝 p] (fun z => f (z,H.root z)) :=
    (H.openSet.eventually_mem hp).mono fun _ h => (H.spec h).2.symm
  have he := ((hk.comp p ((hasFDerivAt_id p).prodMk hj)).congr_of_eventuallyEq hh).unique (hasFDerivAt_const 0 p)
  have hb : fderiv ℝ (fun z => f (p,z)) y = K.comp (ContinuousLinearMap.inr ℝ V E) :=
    (hk.comp y (hasFDerivAt_prodMk_right p y)).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hc : K (v,J v) = 0 := DFunLike.congr_fun he v
  have ht : K (0,J v) = -K (v,0) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add,show ((0:V),J v) + (v,(0:E)) = (v,J v) by simp]
    exact hc
  have hd := (H.localNewton p hp).linear_bound hy (J v)
  rw [hb] at hd
  change ‖J v‖ ≤ 2 * ‖A (K (0,J v))‖ at hd
  rw [ht,map_neg,norm_neg] at hd
  calc
    _ ≤ 2 * ‖A (K (v,0))‖ := hd
    _ ≤ 2 * (‖A‖ * (‖K‖ * ‖(v,(0:E))‖)) := by
      gcongr
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
    _ = _ := by simp only [K,y,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v),mul_assoc]

theorem bounded_root {l : Filter V} (H : RootBox U f A x r) (hu : U ∈ l)
    (ht : Tendsto H.root l (𝓝 x)) (hf : BoundedSlope (l ×ˢ 𝓝 x) f) : BoundedSlope l H.root := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  refine ⟨?_,2*‖A‖*C,by positivity,?_⟩
  · filter_upwards [hu] with z hz
    exact (H.analytic_root z hz).differentiableAt
  filter_upwards [hu,(tendsto_id.prodMk ht).eventually hb] with z hz hb
  exact (slope_root H hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))

end Hilbert16.Insertion
