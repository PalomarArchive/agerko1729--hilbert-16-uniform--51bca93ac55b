module

public import Hilbert16.Insertion.Plan.Partial
public import Hilbert16.Insertion.First.Narrow

@[expose] public section

/-! Activate the independent lower inputs and use the pivot as a new width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial
variable (P : Partial r b hσ n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)

def position := fun i => C.raise v.W (P.p i,A.z (σ i))
abbrev start : C.Start v.W v.c σ hσ P.position := P.active
abbrev top := P.start.top
abbrev read := P.start.read
abbrev index := σ ∘ P.active.τ
abbrev map : P.top.points →L[ℝ] X.points := (C.upper v.W).original.comp P.read.toContinuousLinearMap

theorem inc : StrictMono P.index := hσ.comp P.active.inc

theorem projects : ∀ᶠ i in atTop, (C.upper v.W).original (P.position i) = X.box.atHit (σ i) := by
  filter_upwards [P.original] with i hi
  rw [position,C.raise_original,hi]
  exact Prod.ext rfl (A.read_coords _)

theorem pivot_eq : pivot C.C ∘ (C.upper v.W).original ∘ P.position =ᶠ[atTop] C.site.w ∘ σ :=
  P.projects.mono fun _ hi => (congrArg _ hi).trans (read_pivot C.C _)

include hu in
theorem widths (f) (hf : f ∈ v.W.widths) : L.Visible (f ∘ (C.upper v.W).physical ∘ P.position) := by
  obtain ⟨e,he⟩ := P.small
  have ha := B.box.hits.eventually (v.agree.filter_mono B.box.ranges_le_nearby)
  have h : L.Visible (f ∘ v.W.physical ∘ input v) :=
    (hu f hf).visible.congr (ha.mono fun _ h => congrArg f h.symm)
  have ht := (v.W.approach v.c).comp (input_goes v)
  exact h.of_ratio ((v.W.tower.roots f hf).ratio ht he h) one_ne_zero

include w a hu in
theorem signed : P.start.field ∈ K.algebra P.top.chart :=
  P.start.signed_of_widths w a L (P.widths hu)

include d w a hb hu in
theorem escape : ∃ S : P.start.Return,S.Escape := by
  apply P.start.escape d w (P.signed w a hu) hb
  filter_upwards [P.pivot_eq,P.width,L.pos] with i hi he hp
  exact fun h => (abs_pos.mp (he.symm ▸ hp)) (hi.symm.trans h)

variable (S : P.start.Return)

theorem anchor : ∀ᶠ i in atTop, S.input (S.Y.box.atHit i) =
    (P.p (S.index i),C.site.w (σ (S.index i))) := by
  filter_upwards [S.anchor,S.index_inc.tendsto_atTop.eventually P.pivot_eq] with i hi hh
  have he := S.split (input_goes v) (S.Y.box.atHit i)
  rw [hi,position,← C.raised_put (input_goes v)] at he
  rw [(C.raisedAxis (input_goes v)).injective ((C.raisedAxis (input_goes v)).put_unpack
    ((C.raisedAxis (input_goes v)).put _))] at he
  exact Prod.ext he.symm ((congrArg (pivot C.C ∘ (C.upper v.W).original) hi).trans hh)

theorem escape_width (h : S.Escape) : S.width ∘ S.Y.box.atHit =ᶠ[atTop] L.r ∘ S.index :=
  (S.escape_width h).trans (S.index_inc.tendsto_atTop.eventually
    (((P.pivot_eq.fun_comp abs).trans P.width)))

end Partial
end Hilbert16.Insertion.Vertex.Centre
