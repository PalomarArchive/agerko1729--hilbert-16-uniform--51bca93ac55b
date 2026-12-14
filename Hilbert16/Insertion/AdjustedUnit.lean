module

public import Hilbert16.Insertion.AdjustedTerm
public import Hilbert16.Insertion.RelativeUnit

@[expose] public section

/-! Every visible lower factor has a visible active counterpart.
Rebuilding its Taylor polynomial changes it by a relative unit. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}

namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z) (hpos : 0 < b)
  {a : Exponent (D.n+1)} (ha : 0 ≤ a) (hv : N.Visible (W.factor a ∘ z))

abbrev raw (_j : C.Adjusted h T M N y z b) (a : Exponent (D.n+1)) := (C.upper W).factor a ∘ y
abbrev built (_j : C.Adjusted h T M N y z b) (a : Exponent (D.n+1)) (n : ℕ) := rebuild T ((C.upper W).factor a) n ∘ y

include j ha hv in
theorem visible_raw : N.Visible (Y.chart.values (j.raw a)) := by
  apply hv.of_ratio (c := 1) _ one_ne_zero
  rcases ha.eq_or_lt with rfl | ha
  · simp only [raw,Workspace.factor,Scales.one,comp_apply,Chart.values,Pi.one_apply,div_one]
    exact tendsto_const_nhds
  obtain ⟨g,hg⟩ := j.small
  exact (D.weight_roots ha).ratio ((W.approach _).comp j.old) hg hv

include j ha hv in
theorem divisor : Divisor Y.chart N (j.raw a) :=
  ⟨j.joint a,j.visible_raw ha hv,.of_forall fun _ => (D.W.pos _ _).ne'⟩

include j ha hv d w hb in
theorem relative {n : ℕ} (hn : 0 < n) :
    JetTest.Rates atTop (clock N) Y.box.atHit 1 (j.built a n / j.raw a - 1) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have ht := j.arrives.comp Y.box.hits
    obtain ⟨q,hq⟩ := Workspace.factor_cost ht ha (j.visible_raw ha hv)
    have h₁ := (C.pivot_term h T).core (C.inputs_core h d w hb)
    have hr := ((C.upper W).factor_roots hb c ha).dampens ht N
    have hm := j.presence.motion Y.box.hits (time N)
    exact fun k => rebuilt_unit T h₁ (j.at_ranges.comp Y.box.hits) N hr hm.near (hm.speed k)
      (j.rates k) hq (fun _ => (D.W.pos _ _).ne') n

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
