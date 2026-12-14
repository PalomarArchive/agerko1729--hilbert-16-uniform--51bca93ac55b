module

public import Hilbert16.Insertion.First.Choice
public import Hilbert16.Insertion.First.Compare

@[expose] public section

/-! Calibration transports the normalized mass and the
ratio of the two widths at the selected anchors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {L N : HitFloor} {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)}
    {v : View C.lower {C.C.H} I.Y L ∅} {s : v.Surface} {t : C.Raised (input_goes v)} {r : Trials v s t}
    (hτ : StrictMono τ) {n k : ℕ} {P : Placement r (I.lift.inc.comp hτ) τ N n k}
    {S : P.start.Return} (R : P.Replay S e) (h : P.Ready) (ha : P.Accurate S)
    (hu : ∃ J : HitFloor,J.Visible C.site.mass)
    (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward) (hw : I.lift.width = I.Y.chart.W.monomial e)

theorem replay_width : Tendsto (fun i => (R.completion h d w a ha).size i / N.r (S.index i)) atTop (𝓝 1) :=
  ha.congr' ((S.output_hit R.path).mono fun _ hi => congrArg (· / _) hi.symm)

theorem replay_mass (hN : N.r = I.lift.widths ∘ τ) :
    Tendsto (R.completion h d w a ha).mass atTop (𝓝 I.lift.limit) := by
  let Z := R.completion h d w a ha
  let l := 2*m.factorial
  have hu := I.lift.unit_ratio.comp (hτ.comp S.index_inc).tendsto_atTop
  have ht := I.replay_width d w a hτ R h ha
  rw [hN] at ht
  have hg := hu.div (ht.pow l) (by simp)
  rw [one_pow,div_one] at hg
  refine hg.congr' (Eventually.of_forall fun i => ?_)
  have hn : I.lift.widths (τ (S.index i)) ≠ 0 := (I.lift.width_pos _).ne'
  change (C.site.mass (S.indices i) / I.lift.widths (τ (S.index i))^l) /
    (Z.size i / I.lift.widths (τ (S.index i)))^l = _
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hn)]
  rfl

include hw in
theorem replay_relative (hn : N.Visible (I.lift.widths ∘ τ))
    (hz : Tendsto (fun i => I.lift.widths (τ i) / N.r i) atTop (𝓝 0)) :
    Tendsto (R.Z.chart.values (R.weight / (R.completion h d w a ha).width)) atTop (𝓝 0) := by
  have he := I.width_order hw
  have hm : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ τ) := by rwa [← hw]
  have hg := P.picked_width hτ.tendsto_atTop he hm
  rw [← hw] at hg
  have ht := ((hg.mul hz).comp S.index_inc.tendsto_atTop).div (I.replay_width d w a hτ R h ha) one_ne_zero
  rw [mul_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [S.mu_hit e R.path,S.index_inc.tendsto_atTop.eventually N.pos] with i hi hp
  let u := (C.upper v.W).factor e (P.position (S.index i))
  let y := I.lift.widths (τ (S.index i))
  have hy : y ≠ 0 := (I.lift.width_pos _).ne'
  change (u / y * (y / N.r (S.index i))) / ((R.completion h d w a ha).size i / N.r (S.index i)) = _
  rw [div_mul_div_cancel₀ hy,div_div_div_cancel_right₀ hp.ne']
  exact congrArg (· / _) hi.symm

end Hilbert16.Insertion.Vertex.Centre.Image

