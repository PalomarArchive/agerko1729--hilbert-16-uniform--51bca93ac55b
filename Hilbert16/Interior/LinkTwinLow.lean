module

public import Hilbert16.Interior.LinkTwinStage
public import Hilbert16.Interior.LinkTwinPacket
public import Hilbert16.Interior.LinkTwinHits

@[expose] public section

/-! # A divergent fast length and a bounded second clock -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {m n : ℕ} {D : Cone m n} (U : Units D) {p : Q} {f : Arg Q m n → ℝ}
  {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
  {q : (Fin N → ℝ) →L[ℝ] Point Q m n}
  (A : Key C q (Relax.select W) (Relax.space (Q × Amplitudes m) n))
  (T : Bridge.Clock C (L ∘ q ∘ C.back))

include A T in
theorem cut_packet (he : Enough U 0) {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time)
    (hs : Step C q (state D f u)) : Packet C q (param (Relax.space Q m) n) (data D f u d) := by
  have h := A.packet
  let v : Point Q m n →L[ℝ] Q :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp (Relax.select W))
  have hv := (limit_hits C q A.limit).fst_nhds.fst_nhds.norm.eventually_lt_const (lt_add_one ‖A.value.1.1‖)
  have hp : Packet C q (coordinates Q) v := Packet.linear v (hv.mono fun _ h => h.le)
  have hw : Step C q W := h.map (U := fun x : Arg Q m n => x.2.2)
    (fun _ => analyticAt_snd.comp analyticAt_snd)
  have hW : Step C q (fun x => d*W x) := hw.packet.map (U := fun x => d*x) (fun _ => analyticAt_const.mul analyticAt_id)
  have ha := cut_values D.slow (fun i => (U.pure i).1.ge) L T hw h₀ h₁
    (a := fun x => x.1.1.2) (fun i => h.map (U := fun x : Arg Q m n => x.1.2 i)
      (fun _ => analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i))
  have hb := cut_values D.fast (fun i => (D.positive i).le.trans (first U he i)) L T hw h₀ h₁
    (a := fun x => x.1.2.1) (fun i => h.map (U := fun x : Arg Q m n => x.2.1 i)
      (fun _ => analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i))
  exact (hp.prod (ha.prod hW.packet)).prod (hb.prod hs.packet)

def Ready (f : Arg Q m n → ℝ) (p : Q) (r : ℝ) := ∀ he : Enough U 0, ∃ H : Short U f p he, r ≤ H.ε

theorem ready (hf : AnalyticAt ℝ f ((p,0),0,0)) : ∃ r > (0:ℝ), Ready U f p r := by
  by_cases he : Enough U 0
  · obtain ⟨H⟩ := short U f p hf he
    exact ⟨H.ε,H.pos,fun _ => ⟨H,le_rfl⟩⟩
  exact ⟨1,zero_lt_one,fun h => (he h).elim⟩

include T in
theorem Hits.low {r e b : ℝ} (h : Hits C q D p b) (G : Room U f p r) (hd : b < gap U G)
    (hr : r ≤ e) (he : Ready U f p e) (hw : Links.low C q W) :
    Displaced C q (endpoint (D.kernel.field f)) := by
  obtain ⟨A,hp,ha,_⟩ := h.data.low W (h.lt.mono fun _ h => h.2.1.le) hw
  have hl := ((A.limit.snd_nhds.snd_nhds.const_mul U.s).mul (tendsto_inv_atTop_zero.comp (Links.high C q L T)))
  rw [mul_zero] at hl
  obtain ⟨hc,hg⟩ := h.good U G hd T hl
  obtain ⟨H,hH⟩ := he hc
  have hR : r ≤ H.ε := hr.trans hH
  have hb : b < H.ε := hd.trans_le ((min_le_left _ _).trans (G.small.trans hR))
  obtain ⟨K,_⟩ := h.data.key
  have h₀ : Step C q (state D f 0) := by
    refine (K.packet.map (U := fun x : Arg Q m n => x.2.2) (fun _ => analyticAt_snd.comp analyticAt_snd)).congr ?_
    exact hg.mono fun _ h => (solves h.valid).1.symm
  have hu : Step C q (state D f 1) := by
    refine Relax.walk (R := fun t => Step C q (state D f t)) (b := |A.value.2.2|) H.pos h₀ ?_
    intro u d hd h₀ h₁ hl hs
    have hk := cut_packet U A T hc h₀ h₁ hs
    let v : Point Q m n →L[ℝ] ℝ := H.grid.s • (d • L)
    have hv : Bridge.Clock C (v ∘ q ∘ C.back) := (T.scale hd).scale H.grid.pos
    have hL := ((high C q L T).const_mul_atTop hd).eventually_gt_atTop H.threshold
    have hp := (A.limit.fst_nhds.dist tendsto_const_nhds).eventually_lt_const (hp.trans_lt hb)
    have ha := A.limit.snd_nhds.fst_nhds.norm.eventually_lt_const (ha.trans_lt hb)
    have hw := (A.limit.snd_nhds.snd_nhds.const_mul d).abs.eventually_lt_const
      (show |d*A.value.2.2| < H.ε by simpa only [abs_mul,abs_of_pos hd] using hl)
    refine hk.signal v hv (Links.layer H.D) (S := closedBall ((p,0,0),0,0) H.ε)
      isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
    filter_upwards [hg,hL,hp,ha,hw] with w h hL hp ha hw
    rw [Prod.dist_eq] at hp
    exact stage U H h hR hd h₀ h₁ hw.le hL (le_of_max_le_left hp.le) ha.le
  exact hu.done (hg.mono fun _ h => analytic_endpoint h.valid)

end Hilbert16.Interior.Links.Twin

