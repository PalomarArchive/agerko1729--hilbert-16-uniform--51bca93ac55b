module

public import Hilbert16.Insertion.Ordered
public import Hilbert16.Insertion.StackExtra

@[expose] public section

/-! Ordered solves under insertion of independent parameters and widths. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}

namespace Surface.Ordered
variable {s : v.Surface} (h : s.Ordered) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include h

theorem parameter (P : Parameter) (hp : K.good (P.graph X.graph)) : (s.parameter hb hs P hp).Ordered := by
  intro N x hx
  let M := v.W.paramExtra
  let Y := Vertex.of hp
  have hr := (Program.param X L U P hp).reads
  let k : Project v (v.parameter P hp) (P.old X.box) := ⟨v.W.param,hr.nearby,.rfl,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  have hh := h (k.arrives (P.goes X.box) hx)
  have he : M.prev X.box.Y ∘ Y.native ∘ x =ᶠ[atTop] X.native ∘ P.old X.box ∘ x := .rfl
  exact hh.lift M he

theorem slot {I : HitFloor} (P : GraphLift X.graph (clock I)) (hp : K.good P.graph)
    (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (s.slot hb hs P hp hv).Ordered := by
  intro N x hx
  let M := v.W.slotExtra (.one P)
  let Y := Vertex.of hp
  have hr := (Program.slot X L U P hp hv).reads
  let k : Project v (v.slot P hp hv) P.old :=
    ⟨v.W.slot (.one P),hr.nearby,v.slot_drop P hp hv,hr.preserves (L.pull P.inc.tendsto_atTop).visible_r⟩
  have hh := h (k.arrives P.goes hx)
  have he : M.prev X.box.Y ∘ Y.native ∘ x =ᶠ[atTop] X.native ∘ P.old ∘ x :=
    Eventually.of_forall fun i => Prod.ext (X.graph.free.apply_symm_apply _).symm rfl
  exact hh.lift M he

end Surface.Ordered
end View

end Hilbert16.Insertion
