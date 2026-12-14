module

public import Hilbert16.Insertion.WorkspaceAdd
public import Hilbert16.Insertion.ProgramPath

@[expose] public section

/-! Record the ordinary coordinates and a differential presentation
on common independent inputs for the whole calculation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

structure View (B : Vertex K) (S : B.fields) (X : Vertex K) (L : HitFloor) (U : X.fields) where
  W : Workspace B X.system
  p : X.points → W.Inputs
  c : W.slots.V × W.P
  goes : Tendsto p X.box.ranges (W.ranges c)
  agree : W.physical ∘ p =ᶠ[X.box.nearby] X.graph.push
  trace : Cleared.ChartTrace (W.ring S) X.chart L p
  recover : W.Ord →L[ℝ] X.box.Y
  offset : X.box.Y
  restored : ∀ z, recover (p z).2 + offset = z.2
  terms : ∀ f ∈ U, Cleared (D := X.chart) (W.ring S) L p f

namespace View
variable (v : View B S X L U)

theorem ordinary : Cleared.Ordinary (v.W.ring S) X.chart L v.p := by
  intro a
  have h : (a.comp v.recover) ∘ Prod.snd ∈ v.W.ring S :=
    RawTerm.input (.inl (.inl (.inr ⟨_,rfl⟩)))
  have ht := (Cleared.from_base (D := X.chart) (L := L) (p := v.p) h).add
    (Cleared.from_base (RawTerm.const (S := v.W.inputs S) (a v.offset)))
  exact ht.congr (Eventually.of_forall fun z => (map_add a _ _).symm.trans (congrArg a (v.restored z)))

theorem weights (a : Exponent X.chart.n) (ha : 0 ≤ a) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (X.graph.W.monomial a) := by
  have h : X.system.W.monomial a ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inr ⟨a,ha,rfl⟩)
  rw [X.graph.mono]
  exact (Cleared.from_base h).congr (v.agree.fun_comp _)

theorem width {u} (h : u ∈ v.W.widths) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (u ∘ X.graph.push) := by
  have hu : u ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inl (.inr ⟨u,h,rfl⟩))
  exact (Cleared.from_base hu).congr (v.agree.fun_comp u)

variable (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
include hb hs

theorem model : Cleared.Model (v.W.ring S) X.chart L v.p :=
  RawTerm.model v.trace v.goes (v.W.core hb hs v.c)

theorem clears {f} (hf : Calculated X.chart L U f) : Cleared (D := X.chart) (v.W.ring S) L v.p f :=
  hf.cleared (v.model hb hs) v.terms v.ordinary v.weights

def evaluate {T} (ht : ∀ f ∈ T, Calculated X.chart L U f) : View B S X L T :=
  { v with terms := fun _ hf => v.clears hb hs (ht _ hf) }

end View
end Hilbert16.Insertion
