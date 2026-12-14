module

public import Hilbert16.Insertion.First.Replay

@[expose] public section

/-! Conditioning of a corrected simultaneous system and
its replay at all floors seeing the trial scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)

structure Ready : Prop where
  base : Core X.box.ranges X.graph.state
  seq : Tendsto τ atTop atTop
  inherited : N.Visible (L.r ∘ τ)
  widths : v.Widths
  square : s.Square (D := A.rest) v.W.original
  inverse : Controls N (r.jacobian (ContinuousLinearMap.id ℝ _) n ∘ P.position)
    (fun _ => ContinuousLinearMap.id ℝ _)

variable (S : P.start.Return)

theorem Accurate.visible {P : Placement r hσ τ N n k} {S : P.start.Return} (h : P.Accurate S) : (P.budget S).Visible (S.width ∘ S.Y.box.atHit) :=
  (P.budget S).visible_r.of_ratio h one_ne_zero

def source (_P : Placement r hσ τ N n k) := (extends_floor N hσ).choose
theorem source_visible : (P.source.pull hσ.tendsto_atTop).Visible N.r := (extends_floor N hσ).choose_spec

namespace Replay
variable {P S} {e : Exponent (B.system.n+1)} (R : P.Replay S e)
    (h : P.Ready) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (ha : P.Accurate S) {J : HitFloor}

abbrev Z := R.Q.Z
abbrev output := S.outputMap R.Q.forward
abbrev weight := S.mu e R.Q.forward

include h in
theorem rank_eq : rank R.Z.box = rank X.box :=
  S.final_rank R.Q (View.Surface.Regular.rank s (.all _) (View.Surface.Regular.all s h.square)) s.dim

include h d w ha in
theorem controls : Controls (P.budget S) (fderiv ℝ R.output ∘ R.Z.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ _) :=
  S.final_inverse R.Q R.path ha.visible (P.budget S).visible_r (r.core d w h.base n) h.inverse R.zero

include h d w a ha in
theorem ready (hj : (J.pull hσ.tendsto_atTop).Visible N.r) :
    Program K X J {F} S.Y (P.outer_fields S) S.indices S.original :=
  P.outer_program d w a h.seq h.inherited h.widths S h.base J hj
    (ha.visible.transfer (hj.pull S.index_inc.tendsto_atTop))

def completion : C.Finish R.Z :=
  S.finish d w a R.Q.first.toContinuousLinearMap R.Q.linear (R.rank_eq h)
    (ready h d w a ha P.source_visible) (R.path.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
    (.inl rfl) (P.outer_field S) (ha.visible.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
    ((R.controls h d w ha).transfer (P.source_visible.pull S.index_inc.tendsto_atTop))

theorem record (hj : (J.pull hσ.tendsto_atTop).Visible N.r) : (R.completion h d w a ha).Record J := by
  have he := hj.pull S.index_inc.tendsto_atTop
  exact ⟨S.output_program (ready h d w a ha hj) (R.path.transfer he) (.inl rfl) (P.outer_field S),
    (ha.visible.transfer he).congr (S.output_hit R.path).symm,(R.controls h d w ha).transfer he⟩

end Replay
end Hilbert16.Insertion.Vertex.Centre.Placement

