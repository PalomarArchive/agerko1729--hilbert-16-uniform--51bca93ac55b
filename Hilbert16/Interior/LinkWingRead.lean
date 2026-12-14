module

public import Hilbert16.Interior.LinkWing
public import Hilbert16.Interior.LinkPacketEval
public import Hilbert16.Interior.LinkExponential

@[expose] public section

/-! # Large length and arbitrary finite total damping -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q} (H : Wing B p)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}

theorem cut_packet (A : Key C q (select W) (space Q n)) (T : Bridge.Clock C (L ∘ q ∘ C.back))
    {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hs : Step C q (state B u)) :
    Packet C q (Links.param (parameter (Q := Q)) n) (data B u d) := by
  have h := A.packet
  let v := (ContinuousLinearMap.fst ℝ Q (Amplitudes n × ℝ)).comp (select W)
  have hv := ((limit_hits C q A.limit).fst_nhds.norm).eventually_lt_const (lt_add_one ‖A.value.1‖)
  have hb : Packet C q (coordinates Q) v := Packet.linear v (hv.mono fun _ h => h.le)
  have hw : Step C q (fun x => d*W x) := h.map (U := fun x : Coord Q n => d*x.2.2)
    (fun _ => analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd))
  have ha : Packet C q (Transfer.RealForm.scalar.pi (Fin n))
      (fun x => B.layers.cut x.1.2.1 (L x) u d) := by
    apply Packet.pi
    intro i
    have hx : Step C q (fun x => x.1.2.1 i) := h.map (U := fun x : Coord Q n => x.2.1 i)
      (fun _ => analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i)
    let t := if B.layers.endAt i then u else u+d
    have ht : 0 ≤ side (B.layers.endAt i) t := by
      cases he : B.layers.endAt i <;> simp [side,t,he,h₀.1,h₁.2]
    have he := transmission (q := q) L T (mul_nonneg (B.layers.positive i).le ht)
    refine (hx.mul he).congr (Eventually.of_forall fun w => ?_)
    let x := arg C q w
    change _*Real.exp (-(B.layers.r i*side (B.layers.endAt i) t*L x)) =
      _*Real.exp (-(B.layers.r i*L x)*side (B.layers.endAt i) t)
    congr 2
    ring
  exact (hb.prod hw.packet).prod (ha.prod hs.packet)

theorem high_length (hb : B.weighted = false) (A : Key C q (select W) (space Q n))
    (T : Bridge.Clock C (L ∘ q ∘ C.back))
    (hp : dist A.value.1 p < H.ε) (ha : ‖A.value.2.1‖ < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B (roomSize B H) (arg C q u)) : Displaced C q (endpoint B.F) := by
  refine end_step B h (walk (R := fun u => Step C q (state B u)) (b := |A.value.2.2|) H.pos (begin_step B h) ?_)
  intro u d hd h₀ h₁ hl hs
  have hg := cut_packet B A T h₀ h₁ hs
  let v : Point Q n →L[ℝ] ℝ := H.grid.s • (d • L)
  have hv : Bridge.Clock C (v ∘ q ∘ C.back) := (T.scale hd).scale H.grid.pos
  have hL := ((high C q L T).const_mul_atTop hd).eventually_gt_atTop H.threshold
  have hp := (A.limit.fst_nhds.dist tendsto_const_nhds).eventually_lt_const hp
  have ha := (A.limit.snd_nhds.fst_nhds.norm).eventually_lt_const ha
  have hw := (A.limit.snd_nhds.snd_nhds.const_mul d).abs.eventually_lt_const
    (show |d*A.value.2.2| < H.ε by simpa only [abs_mul,abs_of_pos hd] using hl)
  have ht : Step C q (fun x => Real.exp (d*W x)*state B (u+d) x) := by
    refine hg.signal v hv (Links.layer H.D) (S := closedBall ((p,0),0,0) H.ε)
      isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
    filter_upwards [h,hL,hp,ha,hw] with w h hL hp ha hw
    exact wing_stage B H hb h hd h₀ h₁ hw.le hL hp.le ha.le
  have he : Step C q (fun x => Real.exp (-(d*W x))) :=
    A.packet.map (U := fun x : Coord Q n => Real.exp (-(d*x.2.2)))
      (fun _ => (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)).neg.rexp')
  refine (he.mul ht).congr (Eventually.of_forall fun w => ?_)
  simp only [comp_apply,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end Hilbert16.Interior.Links.Relax
