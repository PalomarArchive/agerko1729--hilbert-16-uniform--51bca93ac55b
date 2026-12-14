module

public import Hilbert16.Interior.LinkKit
public import Hilbert16.Interior.LinkSignedBox

@[expose] public section

/-! # Choosing the smaller damped domain inside a uniform signed collar -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Damped Q n} {p : Q}

theorem small_root (h : AnalyticAt ℝ B.f (p,0,0)) (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0))
    {d : ℝ} (hd : 0 < d) :
    ∃ O K ρ, ∃ _G : B.Kit O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧ IsCompact K ∧ K ⊆ closedBall p d ∧ ρ ≤ d := by
  have ht : ContinuousAt (fun w : KernelArg Q n => (w.1,w.2.1)) (p,0,0) := by fun_prop
  obtain ⟨O,K,ρ,ho,hm,hs,hk,hh,hρ,hd,ha⟩ := small_box (h.eventually_analyticAt.and
    (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp))))) hd
  have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
    (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
  obtain ⟨G⟩ := B.kit O hk hs hρ hρ
    ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩
  exact ⟨O,K,ρ,G,ho,hm,hk,hh,hd⟩

theorem collar_near (hb : B.weighted = false) (h : AnalyticAt ℝ B.f (p,0,0))
    (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0)) {r : ℝ} (hr : 0 < r) :
    ∃ d > (0:ℝ), d ≤ r ∧ Safe B (closedBall p d) d r := by
  obtain ⟨O,K,ρ,G,ho,_,hc,_,hρ⟩ := small_root h hu hp hr
  have hv := G.pos.trans_le G.small
  obtain ⟨δ,hδ,hs,ht⟩ := room B hb hc hv hv G.regular
  obtain ⟨ε,hε,hO⟩ := Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds ho)
  let d := min (ε/2) δ
  have hd : d ≤ δ := min_le_right _ _
  have hk := ((closedBall_subset_ball ((min_le_left (ε/2) δ).trans_lt (half_lt_self hε))).trans hO).trans G.subset
  refine ⟨d,lt_min (half_pos hε) hδ,hd.trans (hs.trans hρ),fun x ⟨hx,ha,hL,hW,hz⟩ => ?_⟩
  obtain ⟨he,hf⟩ := ht x ⟨hk hx,ha.trans hd,(neg_le_neg hd).trans hL,(neg_le_neg hd).trans hW,hz.trans hd⟩
  exact ⟨he,fun t h => (hf t h).trans hρ⟩

end Hilbert16.Interior.Links.Relax

