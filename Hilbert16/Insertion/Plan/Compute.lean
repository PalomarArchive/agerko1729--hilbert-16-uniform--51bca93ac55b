module

public import Hilbert16.Insertion.Plan.Pick

@[expose] public section

/-! All the restored terms are computed by a recorded program on the activated chart. -/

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

def fields : P.top.fields :=
  insert (F ∘ P.map) (pulled {f | C.UpTerm (input_goes v) f} P.read)

include d w hb in
theorem computed (u : s.E →L[ℝ] ℝ) : (u ∘ r.value n) ∘ P.read ∈ P.fields :=
  .inr ⟨_,r.computed d w hb n u,rfl⟩

include d w hb hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    Program K X J {F} P.top P.fields P.index P.map := by
  let U := insert F C.seeds
  have h : Program K X J U P.top (pulled ((C.upper v.W).inputs U) P.read) P.index P.map :=
    P.active.program J U (fun f hf => (P.widths hu f hf).transfer hj)
  have h' : Program K X J {F} P.top _ P.index P.map := h.before (by
    rintro f (rfl|hf)
    · exact .input rfl
    exact C.seed_calc J _ hf)
  apply h'.after P.inc
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact .input ⟨_,.inl (.inl (.inl ⟨F,.inl rfl,rfl⟩)),rfl⟩
  have ht : Tendsto P.read P.top.box.ranges (C.raisedBox (input_goes v)).ranges := by
    rw [C.raised_ranges]; exact P.active.goes
  refine Unscaled.calculated (D := P.top.chart) hf P.read.toContinuousLinearMap P.read.surjective ht (C.inputs_core _ d w hb) ?_
  intro g hg
  refine .input ⟨g,?_,rfl⟩
  rcases hg with (((⟨f,hf,rfl⟩ | h) | h) | h)
  · exact .inl (.inl (.inl ⟨_,.inr hf,rfl⟩))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h


variable (S : P.start.Return)

abbrev outer_fields := insert S.width (pulled P.fields S.project)
theorem outer_field : F ∘ (C.upper v.W).original ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inl rfl,rfl⟩

include d w in
theorem outer_computed (hb : Core X.box.ranges X.graph.state) (q : s.E →L[ℝ] ℝ) :
    q ∘ r.value n ∘ S.p ∈ P.outer_fields S := .inr ⟨_,P.computed d w hb q,rfl⟩

include d w a hb hu in
theorem outer_program (J : HitFloor)
    (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
    (he : (J.pull (hσ.comp (S.index_inc)).tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K X J {F} S.Y (P.outer_fields S) (σ ∘ S.index) ((C.upper v.W).original ∘ S.p) := by
  have ht := P.program d w hb hu J hj
  have hs : Calculated P.top.chart (J.pull P.inc.tendsto_atTop) P.fields P.start.field := .input (.inl rfl)
  have hc := P.start.calculated (P.signed w a hu) hs
  exact ht.append P.inc (S.program hc he)


end Partial
end Hilbert16.Insertion.Vertex.Centre
