module

public import Hilbert16.Insertion.First.Mass
public import Hilbert16.Insertion.First.Visibility

@[expose] public section

/-! When the height dominates the visible centre width,
replay at the absolute height floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)

variable {L : HitFloor} (hw : L.Visible C.site.w)
    (hm : (C.site.floor hw).Visible C.site.mass) (hh : I.lift.Escapes)

abbrev high := (C.site.floor hw).pull I.lift.inc.tendsto_atTop

include hh in
theorem high_ratio : Tendsto (fun i => I.lift.widths i / (I.high hw).r i) atTop (𝓝 0) := by
  have h := hh.relative.abs
  rw [abs_zero] at h
  refine h.congr' (.of_forall fun i => ?_)
  have hp : 0 < I.lift.widths i := I.lift.width_pos _
  rw [abs_div,abs_of_pos hp]
  rfl

include d w a hb hr hm hh in
set_option maxHeartbeats 900000 in
theorem promote : Nonempty (X.Result F) := by
  obtain ⟨e,he⟩ := I.width
  let N := I.high hw
  have hn : N.Visible I.lift.widths := I.lift.width_visible hm
  have hv : ∀ᶠ i in atTop, |I.lift.heights i| ≤ 1 * N.r i := .of_forall fun _ => by rw [one_mul]; rfl
  obtain ⟨p⟩ := I.choose d w a hb hr strictMono_id he hm N.visible_r hn hv
  have h := p.ready
  obtain ⟨S,hS⟩ := p.P.escaped d w a h.seq h.inherited h.widths hb
    (I.lift.inc.tendsto_atTop.eventually hw.nonzero)
  have ha : p.P.Accurate S := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [p.P.escape_width S hS,S.index_inc.tendsto_atTop.eventually N.pos] with i hi hu
    change 1 = (S.width ∘ S.Y.box.atHit) i / _
    rw [hi]
    exact (div_self hu.ne').symm
  obtain ⟨R⟩ := p.replay S ha
  let T := R.completion h d w a ha
  have hj (J : HitFloor) (hv : J.Visible (X.chart.values F)) : T.Record J :=
    R.record h d w a ha (I.escaped_cost hw hh hv)
  have ht : JetTest.Germ R.Z.box T.ratio (fun _ => S.shift) := S.output_escape hS R.path
  have hf : ∀ j ≤ m, JetTest.Controlled R.Z.box (T.normalized R.weight j) :=
    I.replay_controlled d w a strictMono_id R h ha ⟨_,hm⟩ p.align he
  exact ⟨T.escape d w a hj ht hS.1 (S.mu_signed e w R.path) (S.mu_joint e R.path).monomial
    (I.replay_relative d w a strictMono_id R h ha he hn (I.high_ratio hw hh)) hf⟩

end Hilbert16.Insertion.Vertex.Centre.Image

