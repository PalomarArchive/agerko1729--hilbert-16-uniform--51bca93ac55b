module

public import Hilbert16.Transfer.ODE.Velocity
public import Hilbert16.Transfer.ODE.Contraction

@[expose] public section

/-! The stable model with a complex damping parameter.
The contraction and its error estimate are in the uniform
norm on the whole arc. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

structure Stable (g : State P → ℂ) (q a : P → ℂ) (U : Set P) (R M : ℝ) : Prop where
  openU : IsOpen U
  pos : 0 < R
  nonneg : 0 ≤ M
  initial : AnalyticOnNhd ℂ a U
  decay : AnalyticOnNhd ℂ q U
  gap : ∀ p ∈ U, 0 < (q p).re ∧ ‖a p‖ + M/(q p).re < R ∧ M/(q p).re ≤ 1/2
  analytic : ∀ p ∈ U, ∀ t : Time, ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ g (p,clock t,z)
  bound : ∀ p ∈ U, ∀ t : Time, ∀ z, ‖z‖ ≤ R → ‖g (p,clock t,z)‖ ≤ M
  lip : ∀ p ∈ U, ∀ t : Time, ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
    ‖g (p,clock t,z) - g (p,clock t,w)‖ ≤ M*‖z-w‖

namespace Stable
variable {g : State P → ℂ} {q a : P → ℂ} {U : Set P} {R M : ℝ}
  (H : Stable g q a U R M) {p : P} {u v : Arc}
include H

lemma trace_hol (hp : p ∈ U) (hu : ‖u‖ ≤ R) (t : Time) :
    AnalyticAt ℂ g (p,clock t,u t) := H.analytic _ hp _ _ ((u.norm_coe_le_norm _).trans hu)

lemma size (hp : p ∈ U) (hu : ‖u‖ ≤ R) : ‖velocity g (p,u)‖ ≤ M := by
  rw [ContinuousMap.norm_le _ H.nonneg]
  intro t
  rw [velocity_eq (H.trace_hol hp hu)]
  exact H.bound _ hp _ _ ((u.norm_coe_le_norm _).trans hu)

lemma distance (hp : p ∈ U) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖velocity g (p,u) - velocity g (p,v)‖ ≤ M*‖u-v‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg H.nonneg (norm_nonneg _))]
  intro t
  rw [ContinuousMap.sub_apply,velocity_eq (H.trace_hol hp hu),velocity_eq (H.trace_hol hp hv)]
  exact (H.lip _ hp _ _ _ ((u.norm_coe_le_norm _).trans hu) ((v.norm_coe_le_norm _).trans hv)).trans
    (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) H.nonneg)

theorem contraction : Contraction (step g q a) U R := by
  refine ⟨H.openU,H.pos,?_,?_,?_⟩
  · rintro ⟨p,u⟩ ⟨hp,hu⟩
    exact step_analytic (H.decay _ hp) (H.initial _ hp) (H.trace_hol hp (mem_closedBall_zero_iff.mp hu))
  · intro p hp u hu
    obtain ⟨hq,hs,_⟩ := H.gap p hp
    refine ((norm_add_le _ _).trans (add_le_add ?_ ?_)).trans_lt hs
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (wave_le hq.le)
    exact (volterra_bound hq _).trans (div_le_div_of_nonneg_right (H.size hp hu) hq.le)
  intro p hp u v hu hv
  obtain ⟨hq,_,hd⟩ := H.gap p hp
  simp only [step,dist_eq_norm,add_sub_add_left_eq_sub,← volterra_sub]
  refine ((volterra_bound hq _).trans (div_le_div_of_nonneg_right (H.distance hp hu hv) hq.le)).trans ?_
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg (u-v))]

theorem solution [CompleteSpace P] : ∃ V : P → Arc, AnalyticOnNhd ℂ V U ∧
    ∀ p ∈ U, ‖V p‖ < R ∧ step g q a (p,V p) = V p :=
  H.contraction.analytic_solution

lemma residual (hp : p ∈ U) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (he : step g q a (p,u) = u)
    {r : Arc} (hr : v = step g q a (p,v) + volterra (q p) r) :
    ‖u-v‖ ≤ 2*(‖r‖/(q p).re) := by
  have ht := H.contraction.compare hp hu hv he
  rw [dist_eq_norm,dist_eq_norm] at ht
  rw [show step g q a (p,v)-v = -volterra (q p) r by linear_combination -hr,norm_neg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (volterra_bound (H.gap _ hp).1 r) two_pos.le)

end Stable
end Hilbert16.Transfer.ODE

