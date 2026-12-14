module

public import Hilbert16.Interior.SceneTiny
public import Hilbert16.Interior.SceneFast

@[expose] public section

/-! # Local independent margins for fast and slow amplitudes -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {m n : ℕ} {p : Q} {f : KernelArg (Space Q m) n → ℝ}

theorem local_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (d ρ : ℝ), p ∈ O.U ∧ O.U ⊆ K ∧ 0 < d ∧ 0 < ρ ∧
      Nonempty (Envelope f (K ×ˢ closedBall 0 d) ρ ρ E) := by
  obtain ⟨L,M,ρ,ho,hk,hM,hρ,h⟩ := near_box h.eventually_analyticAt
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (L.isOpen.mem_nhds ho)
  obtain ⟨O,hp,hO⟩ := inner_domain (closedBall_mem_nhds p (half_pos hδ))
  let K := closedBall p (δ/2)
  have hs : K ×ˢ closedBall 0 (δ/2) ⊆ M := by
    intro w hw
    apply hk (he ?_)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ),
      (mem_closedBall.mp hw.2).trans_lt (half_lt_self hδ)⟩
  exact ⟨O,K,δ/2,ρ,hp,hO,half_pos hδ,hρ,Envelope.construct E
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hρ hρ
    (fun w hw => h w ⟨hs hw.1,hw.2⟩)⟩

end Hilbert16.Interior.Scene

