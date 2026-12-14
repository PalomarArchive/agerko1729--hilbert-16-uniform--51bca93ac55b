module

public import Hilbert16.Insertion.First.Bounded
public import Hilbert16.Insertion.First.Escape
public import Hilbert16.Insertion.First.Return

@[expose] public section

/-! Choose the first solve using data in the independent
workspace, before its activation or any extraction of a subsequence. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hf : P.field ∈ K.algebra P.top.chart) {e : Exponent (D.n+1)}

theorem at_pivot (i) : pivot P.contacts (P.box.atHit i) = pivot C.C ((C.upper W).original (x (P.τ i))) := by
  rw [P.pivot_eq]
  exact congrArg (pivot C.C ∘ (C.upper W).original) (P.hit i)

include d w a hf in
theorem bounded (he : 0 < e) {M : ℝ} (hr : ∀ᶠ i in atTop,
    |pivot C.C ((C.upper W).original (x i)) / D.W.monomial e ((C.upper W).physical (x i))| ≤ M) :
    ∃ S : P.Return, S.Bounded e := by
  apply OuterSolve.bounded P.contacts d w a hf he (M := M)
  apply Eventually.frequently
  filter_upwards [P.inc.tendsto_atTop.eventually hr] with i hi
  change |pivot P.contacts (P.box.atHit i) / P.top.chart.W.monomial e (P.box.atHit i)| ≤ M
  rw [P.at_pivot,P.monomial]
  change |pivot C.C _ / D.W.monomial e ((C.upper W).physical (P.read (P.box.atHit i)))| ≤ M
  rw [show P.read (P.box.atHit i) = _ from P.hit i]
  exact hi

include d w hf in
theorem escape (hb : Core X.box.ranges X.graph.state)
    (hn : ∀ᶠ i in atTop, pivot C.C ((C.upper W).original (x i)) ≠ 0) :
    ∃ S : P.Return, S.Escape := by
  apply OuterSolve.escape P.contacts d w hf (P.state_core hb)
  exact (P.inc.tendsto_atTop.eventually hn).mono fun i hi => (P.at_pivot i).symm ▸ hi

namespace Return
variable {P} (S : P.Return)

theorem direct_width (h : S.Bounded e) : S.width = D.W.monomial e ∘ (C.upper W).physical ∘ S.p := by
  rw [h.1,P.monomial]; rfl

theorem const_ratio (h : S.Escape) : S.ratio = fun _ => S.shift := by
  funext z
  simp only [OuterSolve.ratio,h.2.1,zero_apply,add_zero]

theorem escape_width (h : S.Escape) :
    S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |pivot C.C ((C.upper W).original (x (P.τ (S.τ i))))| :=
  h.2.2.mono fun _ hi => hi.trans (congrArg abs (P.at_pivot _))
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre
