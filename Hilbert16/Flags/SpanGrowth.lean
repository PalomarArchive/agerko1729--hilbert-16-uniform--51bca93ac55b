module

public import Hilbert16.Flags.SpanReading

@[expose] public section

/-! A strictly negative leading order of a horizontal derivative
is incompatible with a bounded signed presentation of the value. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Transfer Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B) (v : B.X)

lemma span_last (w : (B.X × B.Y) × ℝ) :
    D.W.Z (Fin.last D.n) (G.span v w) = G.W.Z (Fin.last D.n) w.1 + w.2 * G.free v (D.index D.M.zero_free) := by
  change D.node (Fin.last D.n).rev _ = D.node (Fin.last D.n).rev _ + _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  change G.free (w.1.1 + w.2 • v) _ = G.free w.1.1 _ + w.2 * G.free v _
  simp

lemma span_last_large (y : B.Y) :
    ∀ᶠ w in alongFree B y, 0 < D.W.Z (Fin.last D.n) (G.span v w) ∧
      G.W.Z (Fin.last D.n) w.1 ≤ 2*D.W.Z (Fin.last D.n) (G.span v w) := by
  have ha : Tendsto (fun w => w.2 * G.free v (D.index D.M.zero_free)) (alongFree B y) (𝓝 0) := by
    have ht : Tendsto Prod.snd (alongFree B y) (𝓝 (0:ℝ)) := tendsto_snd
    simpa only [zero_mul] using ht.mul_const (G.free v (D.index D.M.zero_free))
  have hb : Tendsto (fun w => G.W.Z (Fin.last D.n) w.1) (alongFree B y) atTop :=
    (G.W.grows y _).comp tendsto_fst
  filter_upwards [ha.eventually_const_lt (by norm_num : (-1:ℝ)<0),hb.eventually_gt_atTop 2] with w ha hb
  rw [G.span_last v]
  constructor <;> linarith

lemma span_growth_bound {e : Exponent (D.n+1)} (he : e < 0)
    {y : B.Y} {s : (B.X × B.Y) × ℝ → ℝ} {c : ℝ}
    (hs : Tendsto s (alongFree B y) (𝓝 c)) (hc : c ≠ 0) :
    ∀ᶠ w in alongFree B y, G.W.Z (Fin.last D.n) w.1 ≤ |G.spanPower v e w.1 w.2 * s w| := by
  have ht := (G.span_growth v y he).atTop_mul_pos (abs_pos.mpr hc) hs.abs
  filter_upwards [G.span_last_large v y,ht.eventually_ge_atTop 2] with w hw ht
  rw [abs_mul,show |G.spanPower v e w.1 w.2| = D.W.monomial e (G.span v w) from abs_of_pos (D.W.pos _ _)]
  refine hw.2.trans ?_
  change 2 ≤ D.W.monomial e (G.span v w) / D.W.Z (Fin.last D.n) (G.span v w) * |s w| at ht
  rwa [div_mul_eq_mul_div,le_div_iff₀ hw.1] at ht

variable {G} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg) {f : B.Scalar}
include h

theorem Linked.horizontal_nonnegative (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f)
    (H : G.W.First (Scales.diff f (v,0))) : 0 ≤ H.order := by
  by_contra! hn
  have hp := h.probe
  obtain ⟨U,hU,hu⟩ := hp.bounded_trim (mem hf) hb
  have hr := hp.presented_normalize h.differential (partials hf (v,0)) H.order
  obtain ⟨V,hV,hv⟩ := hp.bounded_trim (mem hr) (Box.bounded_of_limit H.limit.self_of_nhds)
  have hd := h.span_derivative v (Box.GermRing.analytic hf) hu hv
  apply H.nonzero
  filter_upwards [h.span_limit v hU,h.span_limit v hV,Box.ordinary_near hd,H.limit,hp.core_limit hV.core hv]
    with y hF hZ hd hl hu
  have : (B.free ×ˢ 𝓝 y).NeBot := (B.hx.prodMk (tendsto_const_nhds (x := y))).neBot
  have he : H.coeff y = (V.centerValue (incline B.Y y)).re := tendsto_nhds_unique hl hu
  rw [he,Pi.zero_apply]
  by_contra hc
  let g := fun w => G.spanPower v H.order w * G.spanRead v V w
  have ha : ∀ᶠ w in alongFree B y, AnalyticAt ℝ (g w.1) w.2 :=
    hZ.1.mono fun w hw => (G.analytic_spanPower v _ w.1 w.2).mul hw
  exact slope_contradiction hF.1 ha hd hF.2 (G.W.grows y _) (G.span_growth_bound v hn hZ.2 hc)

theorem Linked.horizontal_limit (hf : f ∈ (G.presented bg).full) (hb : B.BoundedValues f) :
    ∃ c, Tendsto (Scales.diff f (v,0)) B.ranges (𝓝 c) := by
  rcases h.probe.presented_order (mem (partials hf (v,0))) with he|⟨⟨H⟩⟩
  · exact ⟨0,tendsto_const_nhds.congr' (he.filter_mono B.ranges_le_nearby).symm⟩
  rcases (h.horizontal_nonnegative v hf hb H).eq_or_lt with h₀|hp
  · have ht := H.limit.self_of_nhds
    rw [← h₀,Scales.normalize_zero] at ht
    exact ⟨_,ht⟩
  exact ⟨0,(H.small hp).self_of_nhds⟩

end Hilbert16.Insertion.StateGraph

