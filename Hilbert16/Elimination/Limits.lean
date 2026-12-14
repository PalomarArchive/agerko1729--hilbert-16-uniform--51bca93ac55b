module

public import Hilbert16.Continuation.Sheet

@[expose] public section

/-!
# A regular limiting equation (§§7.9, 8.89)

Joint convergence of the state Jacobian allows fixing a positive
radius *before* the far threshold. Compactness of the state ball
gives an open input set even for a filter supported on a sequence.
-/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {l : Filter P} {K : P × E → E} {x : E} {A : E →L[ℝ] E}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem ds_eq {p : P} {y : E} (hf : DifferentiableAt ℝ K (p,y)) :
    ds K (p,y) = fderiv ℝ (fun v => K (p,v)) y :=
  (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)).fderiv.symm

private def error (A : E →L[ℝ] E) (K : P × E → E) (w : P × E) :=
  ‖ContinuousLinearMap.id ℝ E - A.comp (ds K w)‖

omit [FiniteDimensional ℝ P] in
private theorem ready_open (A : E →L[ℝ] E) (K : P × E → E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsOpen {p : P | (∀ y ∈ closedBall x r, AnalyticAt ℝ K (p,y) ∧ error A K (p,y) < 1/2) ∧
      ‖A (K (p,x))‖ < r/2} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have hv : ∀ᶠ q in 𝓝 p, ∀ y ∈ closedBall x r, AnalyticAt ℝ K (q,y) ∧ error A K (q,y) < 1/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨ha,he⟩ := hp.1 _ hy
    have hd : ContinuousAt (error A K) (p,y) := by
      have hf := ha.fderiv.continuousAt
      unfold error ds
      fun_prop
    exact ha.eventually_analyticAt.and (hd.eventually_lt continuousAt_const he)
  have hc : ContinuousAt (fun q => ‖A (K (q,x))‖) p := by
    have ha := (hp.1 x (mem_closedBall_self hr.le)).1.continuousAt
    fun_prop
  exact hv.and (hc.eventually_lt continuousAt_const hp.2)

omit [FiniteDimensional ℝ P] in
/-- One analytic root determination over an open set large in l. -/
theorem exists_rootBox (J : E ≃L[ℝ] E)
    (ha : ∀ᶠ w in l ×ˢ 𝓝 x, AnalyticAt ℝ K w)
    (hd : Tendsto (ds K) (l ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)))
    (hz : Tendsto (fun p => K (p,x)) l (𝓝 0)) :
    ∃ U ∈ l, ∃ r > 0, ∃ B : RootBox U K (J.symm : E →L[ℝ] E) x r, Tendsto B.root l (𝓝 x) := by
  let A : E →L[ℝ] E := J.symm
  have hj : A.comp (J : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext J.symm_apply_apply
  have he : Tendsto (error A K) (l ×ˢ 𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun v : E →L[ℝ] E => ‖ContinuousLinearMap.id ℝ E - A.comp v‖) := by fun_prop
    have hh := (hc.tendsto (J : E →L[ℝ] E)).comp hd
    rw [hj,sub_self,norm_zero] at hh
    exact hh
  obtain ⟨S,hS,T,hT,he⟩ := mem_prod_iff.mp
    (ha.and (he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))))
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  let U := {p : P | (∀ y ∈ closedBall x r, AnalyticAt ℝ K (p,y) ∧ error A K (p,y) < 1/2) ∧
    ‖A (K (p,x))‖ < r/2}
  have h₀ : Tendsto (fun p => ‖A (K (p,x))‖) l (𝓝 0) := by
    simpa only [comp_apply,map_zero,norm_zero] using ((A.continuous.tendsto 0).comp hz).norm
  have hu : U ∈ l := by
    filter_upwards [hS,h₀.eventually (eventually_lt_nhds (half_pos hr))] with p hp hh
    exact ⟨fun y hy => he ⟨hp,ht hy⟩,hh⟩
  have B : RootBox U K A x r := {
    openSet := ready_open A K x hr
    analytic := fun p hp y hy => (hp.1 _ hy).1
    localNewton := fun p hp => {
      positive := hr
      injective := J.symm.injective
      diff := fun y hy => (hp.1 _ hy).1.differentiableAt.comp y
        (hasFDerivAt_prodMk_right p y).differentiableAt
      error := fun y hy => by
        rw [← ds_eq (hp.1 _ hy).1.differentiableAt]
        exact (hp.1 _ hy).2.le }
    room := fun p hp => hp.2 }
  refine ⟨U,hu,r,hr,B,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hu,h₀.eventually (eventually_lt_nhds (half_pos hε))] with p hp he
  rw [dist_comm]
  exact (B.displacement hp (mem_closedBall_self hr.le)).trans_lt (by linarith)

end Hilbert16.Elimination
