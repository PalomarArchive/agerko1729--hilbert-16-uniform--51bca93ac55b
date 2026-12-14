module

public import Hilbert16.Insertion.First.Mass
public import Hilbert16.Insertion.First.Visibility

@[expose] public section

/-! The bounded return of the derivative-centre recursion.
The earlier centre mass is the sole work floor in the
lower-dimensional call. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)

include d w a hb hr

set_option maxHeartbeats 900000 in
theorem rescale (hu : ∃ L : HitFloor,L.Visible C.site.mass) (hl : Nonempty I.lift.BoundedLift) :
    Nonempty C.Scale := by
  obtain ⟨V⟩ := hl
  obtain ⟨e,he⟩ := I.width
  let N := I.tolerance V
  have hn : N.Visible (I.Y.chart.values (I.Y.chart.W.monomial e) ∘ V.φ) := by
    rw [← he]; exact N.visible_r
  have hh : ∀ᶠ i in atTop, |C.site.w (I.lift.σ (V.φ i))| ≤
      (|V.u|+1) * I.Y.chart.W.monomial e (I.Y.box.atHit (V.φ i)) := by
    rw [← he]; exact I.bounded_height V
  obtain ⟨p⟩ := I.choose d w a hb hr V.inc he (Lower.visible hu) (I.bounded_inherited V hu)
    N.visible_r (I.bounded_height V)
  have h := p.ready
  have hv := I.width_order he
  obtain ⟨S,hS⟩ := p.P.bounded d w a h.seq h.inherited h.widths hv hn hh
  have ha : p.P.Accurate S := by
    have ht := p.P.width_ratio h.seq S hv hS hn
    rw [← he] at ht
    exact ht
  obtain ⟨R⟩ := p.replay S ha
  let T := R.completion h d w a ha
  have hj (J : HitFloor) (hv : J.Visible C.site.mass ∨ J.Visible (X.chart.values F)) : T.Record J :=
    R.record h d w a ha (I.bounded_cost V hu hv)
  have ht : JetTest.Transverse (S.finalAxis hS R.Q) T.ratio := S.output_transverse hS R.Q R.path
  have hf : ∀ j ≤ m, JetTest.Fixed {S.finalAxis hS R.Q} (T.absCoeff j) :=
    I.replay_fixed d w a V.inc R h ha hu p.align he hS
  exact ⟨T.bounded d w a hj ht hf I.lift.positive (I.replay_mass d w a V.inc R h ha rfl)⟩

end Hilbert16.Insertion.Vertex.Centre.Image

