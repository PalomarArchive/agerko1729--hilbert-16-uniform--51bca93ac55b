module

public import Hilbert16.Insertion.AdjustedUnit

@[expose] public section

/-! The two weight representatives. Only the rebuilt one
is used as a denominator in the ordered scalar solves. -/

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
  {n : ℕ} (hn : b ≤ n) {U : Y.fields} (hu : Y.available U)
  (hU : ∀ g, C.UpTerm h g → g ∘ y ∈ U)

include j d w hb hξ hpos ha hn in
theorem weight_jets :
    (∀ k, Dampens atTop (clock N) ξ k (W.factor a ∘ M.project)) ∧
    ∀ k, Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (W.factor a ∘ M.project) (j.built a n) := by
  have he : W.factor a =ᶠ[(C.raisedAxis h).rest.nearby] (C.upper W).factor a ∘ StateGraph.embed T :=
    (C.embed_physical h T).symm.fun_comp _
  have hl := W.factor_roots (C.graph_core d w hb) c ha
  have ht : Tendsto M.project (map ξ atTop) (W.ranges c) := by
    rw [tendsto_map'_iff,hξ]; exact j.old
  have hh : Core (C.raisedBox h).ranges ((C.upper W).factor a) := by
    rw [C.raised_ranges]; exact ((C.upper W).factor_roots hb c ha).core
  exact ⟨(hl.along (.linear M.project) ht).dampens tendsto_map N,
    fun k => j.term d w hb hξ hpos hl.core hh he hn k⟩

include j d w hb ha hv hpos hn hu hU in
theorem built_divisor : j.built a n ∈ U ∧ Divisor Y.chart N (j.built a n) := by
  have hf : C.UpTerm h ((C.upper W).factor a) := .input (.inr ⟨a,ha,rfl⟩)
  have hg := hU _ (Unscaled.computed T (C.pivot_term h T) (C.inputs_core h d w hb) hf n)
  have hh : 0 < n := Nat.cast_pos.mp (hpos.trans_le hn)
  exact ⟨hg,relative_divisor d (hu _ (hU _ hf)) (hu _ hg) (j.divisor ha hv) (j.relative d w hb ha hv hh)⟩

end Adjusted

end Hilbert16.Insertion.Vertex.Centre
