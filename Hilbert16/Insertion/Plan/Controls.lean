module

public import Hilbert16.Insertion.Plan.Adjusted
public import Hilbert16.Insertion.First.Cursor

@[expose] public section

/-! Inversion after all the regular solves in the augmented system. -/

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


abbrev projection := E.back ∘ Q.forward
abbrev finalSize := E.size ∘ Q.forward

include hq in
theorem finalWidth : E.finalSize Q ∘ Q.Z.box.atHit =ᶠ[atTop] E.N.r :=
  EventuallyEq.trans (hq.reads.hits.mono fun _ h => congrArg E.size h) E.width

include d w hb hq hz in
theorem controls : Controls E.N (fderiv ℝ (E.projection Q) ∘ Q.Z.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Q.Z.points) := by
  apply Q.inverse hq
  have hi := (Q.Z.box.hits.eventually hq.path.choose.smooth).mono fun _ h => h.differentiableAt
  have hv := E.N.visible_r.congr (E.finalWidth Q hq).symm
  have hh := Q.Z.box.hits.eventually (eventually_bind.mp hz)
  refine E.S.narrow_control tendsto_id b E.param hq.reads.hits hi hv E.N.visible_r
    (r.core d w hb n) P.control ?_ k ?_
  · exact hh.mono fun _ h => h.mono fun _ h => E.exact_row h
  exact hh.mono fun _ h => h.mono fun _ h => E.extra_row h

theorem rank_eq (hr : s.Regular b) : rank Q.Z.box = rank X.box :=
  E.S.final_added_rank b E.param Q (hr.rank s b) s.dim

def first := (v.W.project.comp E.M.free).comp Q.first.toContinuousLinearMap

theorem fixed (z : Q.Z.points) : (E.projection Q z).1 = E.first Q z.1 := by
  change (E.S.original (E.param.old (Q.forward z))).1 = _
  rw [E.S.original_free,E.param.exact_old,Q.linear]
  rfl

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
