module

public import Hilbert16.Insertion.Plan.Normalize
public import Hilbert16.Insertion.First.Visibility

@[expose] public section

/-! Narrow promotion: the transverse pivot dominates every normalized lower coefficient. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state)
include d w a hb

set_option maxHeartbeats 1800000 in
theorem close_plan (hw : L.Visible C.site.w) (hm : (C.site.floor hw).Negligible C.site.mass)
    (hplan : Plan K C.lower C.C.H (C.site.floor hw)) : Nonempty (X.Result F) := by
  obtain ⟨p⟩ := hplan.terminal d w a (C.graph_core d w hb) (C.mass_core d w) C.mass
  let v := p.v
  have hx := (input_goes v).congr'
    ((v.states_eq.symm.filter_mono p.Y.box.ranges_le_nearby).comp_tendsto p.Y.box.hits)
  have hos := p.order (View.Arrives.hits v)
  let c := (m:ℝ)+1
  have hc : (m:ℝ) < c := lt_add_one _
  have hpos : 0 < c := (Nat.cast_nonneg m).trans_lt hc
  obtain ⟨q,hq,hQ⟩ := hos.run w d a hx hpos
  obtain ⟨k,hk⟩ := exists_nat_gt q
  obtain ⟨t⟩ := C.raised_contact (input_goes v)
  obtain ⟨r⟩ := exists_trials v p.s d w hb t
  have he := r.partial_place d w a hb p.regular p.inc p.motion (.of_forall fun _ => rfl) k
  obtain ⟨n,⟨P⟩,hn⟩ := (he.and (eventually_ge_atTop k)).exists
  obtain ⟨E⟩ := P.augment d w a hb p.widths
  obtain ⟨R⟩ := E.execute d w a hb p.widths (P.floor hw) hpos hq hk.le hn hQ
  let D := E.finish d w a hb p.widths R.Q R.run.path (R.run.zero p.s.dim) (P.floor hw) p.regular
  have hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra p.Y.chart := fun _ h => p.signed w h
  have hrec : ∀ J : HitFloor,J.Visible (X.chart.values F) → D.Record J :=
    fun _ h => D.record (C.narrow_cost hw hm h)
  exact ⟨D.dominant d w a hrec (E.finalRatio R.Q R.run.path) E.escape.1
    (R.controlled d w hv p.suppressed D rfl rfl hc)
    (R.mass_zero d w hv p.suppressed D rfl rfl hc)⟩

end Hilbert16.Insertion.Vertex.Centre
