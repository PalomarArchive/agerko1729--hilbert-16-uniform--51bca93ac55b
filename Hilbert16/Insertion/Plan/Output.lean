module

public import Hilbert16.Insertion.Plan.Controls

@[expose] public section

/-! The replayed narrow placement is a recorded return to the caller's dimension. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)

variable (Q : E.M.Cursor B.box.Y)
  (hq : Program K E.Y E.N E.fields Q.Z (pulled E.fields Q.forward) id Q.forward)
  (hz : E.G ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0)

variable {J : HitFloor} (hj : (J.pull hσ.tendsto_atTop).Visible L.r)
include d w a hb hu hq hj in
theorem finalProgram :
    Program K X J {F} Q.Z {F ∘ E.projection Q,E.finalSize Q} E.index (E.projection Q) := by
  have hv : (J.pull E.inc.tendsto_atTop).Visible E.N.r := hj.pull E.S.index_inc.tendsto_atTop
  refine ((E.program d w a hb hu J hj).append E.inc (hq.transfer hv)).restrict ?_
  rintro _ (rfl|rfl)
  · exact ⟨_,E.field,rfl⟩
  exact ⟨_,E.width_mem,rfl⟩

include d w a hb hu hq hz hj in
def finish (hr : s.Regular b) : C.Finish Q.Z where
  σ := E.index
  inc := E.inc
  map := E.projection Q
  first := E.first Q
  free := E.fixed Q
  rank_eq := E.rank_eq Q hr
  width := E.finalSize Q
  pos _ := E.S.pos _
  small := (E.S.small.comp E.param.goes).comp hq.reads.goes
  joint := (E.S.joint.pull E.param.goes (E.param.program E.N ∅).reads.joint).pull hq.reads.goes hq.reads.joint
  roots := E.roots.along (.projection d w (hq.pull w a) hq.reads.goes Q.first.toContinuousLinearMap Q.linear) hq.reads.goes
  floor := J
  program := E.finalProgram d w a hb hu Q hq hj
  visible := (hj.pull E.S.index_inc.tendsto_atTop).congr (E.finalWidth Q hq).symm
  controls := (E.controls d w hb Q hq hz).transfer (hj.pull E.S.index_inc.tendsto_atTop)

include hq in
theorem finalRatio :
    JetTest.Germ Q.Z.box ((pivot C.C ∘ E.projection Q) / E.finalSize Q) (fun _ => E.S.shift) := by
  have he := E.S.ratio_eq
  rw [E.S.const_ratio E.escape] at he
  exact Q.Z.box.hits.eventually (eventually_bind.mp
    ((E.param.program E.N ∅).reads.nearby.comp hq.reads.nearby |>.eventually he))

theorem background (x : Q.Z.points) :
    (A.unpack (E.projection Q x)).1 = v.W.original (E.M.project (Q.forward x)) := by
  change (A.unpack (E.S.original (E.param.old (Q.forward x)))).1 = _
  rw [E.S.original_rest,show E.M.project = _ from E.S.added_project E.param]; rfl

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
