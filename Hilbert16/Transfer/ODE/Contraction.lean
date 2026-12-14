module

public import Hilbert16.Implicit.Tube
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! A bounded holomorphic contraction with parameters.
The solution remains in the interior of its working ball. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology
open Metric Function
open scoped NNReal

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

structure Contraction (F : P × E → E) (U : Set P) (R : ℝ) : Prop where
  openU : IsOpen U
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 R)
  maps : ∀ p ∈ U, ∀ x, ‖x‖ ≤ R → ‖F (p,x)‖ < R
  bound : ∀ p ∈ U, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist (F (p,x)) (F (p,y)) ≤ dist x y/2

namespace Contraction
variable {F : P × E → E} {U : Set P} {R : ℝ} (H : Contraction F U R)
  {p : P} {x y : E}
include H

omit [CompleteSpace P] [CompleteSpace E] in
lemma compare (hp : p ∈ U) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (he : F (p,x) = x) :
    dist x y ≤ 2 * dist (F (p,y)) y := by
  have h := H.bound p hp _ _ hx hy
  rw [he] at h
  linarith [dist_triangle x (F (p,y)) y]

omit [CompleteSpace P] [CompleteSpace E] in
lemma lipschitz (hp : p ∈ U) : LipschitzOnWith (1/2:ℝ≥0) (fun x => F (p,x)) (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa [div_eq_mul_inv,mul_comm] using H.bound p hp x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)

omit [CompleteSpace P] in
lemma solve (hp : p ∈ U) : ∃ x, ‖x‖ < R ∧ F (p,x) = x := by
  let G := fun x => F (p,x)
  let S := closedBall (0:E) R
  have hg : MapsTo G S S := fun x hx => mem_closedBall_zero_iff.mpr (H.maps p hp x (mem_closedBall_zero_iff.mp hx)).le
  have hc : ContractingWith (1/2:ℝ≥0) (hg.restrict G S S) := by
    refine ⟨by norm_num,?_⟩
    exact fun x y => H.lipschitz hp x.2 y.2
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hg hc
    (mem_closedBall_self H.pos.le) (edist_ne_top _ _)
  exact ⟨x,he ▸ H.maps p hp x (mem_closedBall_zero_iff.mp hx),he⟩

theorem analytic_solution : ∃ u : P → E, AnalyticOnNhd ℂ u U ∧ ∀ p ∈ U, ‖u p‖ < R ∧ F (p,u p) = u p := by
  classical
  let u : P → E := fun p => if h : p ∈ U then (H.solve h).choose else 0
  have hu p (hp : p ∈ U) : ‖u p‖ < R ∧ F (p,u p) = u p := by
    simp only [u,dite_eq_left hp]
    exact (H.solve hp).choose_spec
  let K := fun z : P × E => z.2 - F z
  have hs : Implicit.Selection (U ×ˢ closedBall 0 R) K u := by
    refine ⟨fun p x h => ⟨⟨h.1,mem_closedBall_zero_iff.mpr (hu _ h.1).1.le⟩,sub_eq_zero.mpr (hu _ h.1).2.symm⟩,
      fun p x h he => ?_⟩
    have hh := H.compare h.1 (mem_closedBall_zero_iff.mp h.2) (hu _ h.1).1.le (sub_eq_zero.mp he).symm
    simpa [(hu _ h.1).2] using hh
  refine ⟨u,fun p hp => ?_,hu⟩
  have ht : closedBall (0:E) R ∈ 𝓝 (u p) := mem_of_superset (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (hu _ hp).1)) ball_subset_closedBall
  have ha := H.analytic (p,u p) ⟨hp,mem_of_mem_nhds ht⟩
  have hb := norm_fderiv_le_of_lipschitzOn ℂ ht (H.lipschitz hp)
  have hd := ha.differentiableAt.comp (u p) (hasFDerivAt_prodMk_right p (u p)).differentiableAt
  let A := fderiv ℂ (fun v => F (p,v)) (u p)
  have hA : ‖A‖ < 1 := hb.trans_lt (by norm_num)
  obtain ⟨v,hv⟩ := isUnit_one_sub_of_norm_lt_one hA
  have hi : (fderiv ℂ (fun v => K (p,v)) (u p)).IsInvertible := by
    have hf := ((hasFDerivAt_id (u p)).sub hd.hasFDerivAt).fderiv
    change fderiv ℂ (fun v => K (p,v)) (u p) = 1-A at hf
    rw [hf,← hv]
    exact ⟨ContinuousLinearEquiv.ofUnit v,rfl⟩
  exact (hs.smooth (prod_mem_nhds (H.openU.mem_nhds hp) ht) top_ne_bot
    (analyticAt_snd.sub ha).contDiffAt hi).analyticAt

end Contraction
end Hilbert16.Transfer.ODE

