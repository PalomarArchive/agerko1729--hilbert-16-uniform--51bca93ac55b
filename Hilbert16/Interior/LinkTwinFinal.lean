module

public import Hilbert16.Interior.LinkTwinHigh
public import Hilbert16.Interior.LinkTwinLow

@[expose] public section

/-! # Independent logarithmic annulus transfers on an admissible real box -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {m n : ℕ} (D : Cone m n) {p : Q} {f : Arg Q m n → ℝ}

theorem supply (hp : Bridge.pure D) (hh : Bridge.lattice D) (hf : AnalyticAt ℝ f ((p,0),0,0)) :
    ∃ O : Domain Q, ∃ K d ρ, ∃ G : Envelope f (TwoClock.working K d) ρ ρ D.envelope,
      p ∈ O.U ∧ Bridge.Margins O ∧ O.U ⊆ K ∧ 0 < d ∧
        Bridge.Code {a | a.Channels Bridge.sourceRings} (D.domain O d G.cap).U (endpoint (D.kernel.field f)) := by
  obtain ⟨U⟩ := units D hp hh
  obtain ⟨H⟩ := joint U f p hf
  obtain ⟨e,he,hS⟩ := ready U hf
  obtain ⟨r,hr,hE,⟨G⟩⟩ := small_envelope (wide U) hf (lt_min he H.pos)
  obtain ⟨d,hd,hG,⟨B⟩⟩ := small_envelope D.envelope hf (gap_pos U G)
  obtain ⟨O,hp,hm,hs⟩ := Bridge.inner_domain (closedBall_mem_nhds p hd)
  let a := Bridge.coneAtom D B isClosed_closedBall hs hd
  have hi (x : Point Q m n) (hx : x ∈ a.box) := (D.mem_domain O hd B.pos x).mp hx
  have hz (x : Point Q m n) (hx : x ∈ a.box) : 0 < L x ∧ 0 < scaled U x := by
    obtain ⟨hl,hw,_⟩ := (D.mem_region _).mp (hi x hx).2.2.2.1
    exact ⟨hl,mul_pos U.pos ((mul_nonneg D.nonneg hl.le).trans_lt hw)⟩
  refine ⟨O,closedBall p d,d,d,B,hp,hm,hs,hd,WithRatios.code (a := a) (v := L) (w := scaled U) ?_ hz⟩
  intro N z C q h hproxy _ l
  have h' : Hits C q D p d := by
    refine ⟨?_,h.mono fun _ h => (hi _ h).2.2.2.1⟩
    filter_upwards [h] with i hx
    obtain ⟨hv,ha,hb,hc,hy⟩ := hi _ hx
    obtain ⟨hl,hw,_⟩ := (D.mem_region _).mp hc
    refine ⟨small_param.mpr ⟨?_,hb.le.trans B.small,hy.le.trans B.small⟩,hl.le,(mul_nonneg D.nonneg hl.le).trans hw.le⟩
    change dist (hits C q i).1.1 (p,0) ≤ d
    rw [Prod.dist_eq,dist_zero_right]
    exact max_le (mem_closedBall.mp (hs hv)) ha.le
  rcases growth C q L (h'.lt.mono fun _ hi => hi.1.le) with hl|hl
  · obtain ⟨M,hM⟩ := h'.bounded hl
    exact Bridge.Atom.bounded_channels q h hM l
  rcases growth C q W (h'.lt.mono fun _ hi => hi.2.1.le) with hw|hw
  · exact (h'.low U hl.some G hG (hE.le.trans (min_le_left _ _)) hS hw).read l
  exact (h'.high U hl.some (hw.some.scale U.pos) G hG H (hE.le.trans (min_le_right _ _)) hproxy).read l

end Hilbert16.Interior.Links.Twin

