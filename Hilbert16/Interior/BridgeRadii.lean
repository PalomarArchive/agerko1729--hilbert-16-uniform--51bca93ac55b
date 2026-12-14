module

public import Hilbert16.Interior.BridgeSupply

@[expose] public section

/-! # Compact analytic working domains with structural margins -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Bridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quad_radius [FiniteDimensional ℝ E] {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Domain.quad (x-p) < c → x ∈ s := by
  let e := Domain.coords E
  have hs : e.symm ⁻¹' s ∈ 𝓝 (e p) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using h)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r^2,sq_pos_of_pos hr,fun x hx => ?_⟩
  have hb : e x ∈ Metric.ball (e p) r := by
    rw [Metric.mem_ball,dist_eq_norm,← map_sub]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hx
  simpa using he hb

theorem inner_domain [FiniteDimensional ℝ E] {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ A : Domain E, p ∈ A.U ∧ Margins A ∧ A.U ⊆ s := by
  obtain ⟨c,hc,hs⟩ := quad_radius h
  let a := fun x => c-Domain.quad (x-p)
  have ha (x) : AnalyticAt ℝ a x :=
    analyticAt_const.sub ((Domain.analytic_quad _).comp (analyticAt_id.sub analyticAt_const))
  exact ⟨Domain.whole.restrict a (fun x _ => ha x),⟨mem_univ _,by simp [a,Domain.quad,hc]⟩,
    Margins.whole.restrict ((Code.const c).sub ((Code.var.sub (.const p)).quad)),fun _ h => hs _ (sub_pos.mp h.2)⟩

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}

theorem near_box {p : Q} {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < ρ ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨O,ho,hm,hs⟩ := inner_domain (closedBall_mem_nhds p (half_pos hr))
  refine ⟨O,closedBall p (r/2),r/2,ho,hm,hs,isCompact_closedBall ..,half_pos hr,fun w hw => h ?_⟩
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right w.2.2,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hr),
    (mem_closedBall.mp hw.2.1).trans_lt (half_lt_self hr),(abs_le.mpr hw.2.2).trans_lt (half_lt_self hr)⟩

variable {m : ℕ} {p : Q} {f : KernelArg (Q × Amplitudes m) n → ℝ}

theorem local_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (d ρ : ℝ), p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < d ∧ 0 < ρ ∧
      Nonempty (Envelope f (K ×ˢ closedBall 0 d) ρ ρ E) := by
  obtain ⟨L,M,ρ,ho,_,hk,hM,hρ,h⟩ := near_box h.eventually_analyticAt
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (L.isOpen.mem_nhds ho)
  obtain ⟨O,hp,hm,hO⟩ := inner_domain (closedBall_mem_nhds p (half_pos hδ))
  let K := closedBall p (δ/2)
  have hs : K ×ˢ closedBall 0 (δ/2) ⊆ M := by
    intro w hw
    apply hk (he ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ),
      (mem_closedBall.mp hw.2).trans_lt (half_lt_self hδ)⟩
  exact ⟨O,K,δ/2,ρ,hp,hm,hO,isCompact_closedBall ..,half_pos hδ,hρ,Envelope.construct E
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hρ hρ
    (fun w hw => h w ⟨hs hw.1,hw.2⟩)⟩

end Hilbert16.Interior.Bridge

