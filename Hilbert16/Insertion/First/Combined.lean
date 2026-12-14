module

public import Hilbert16.Insertion.First.Placement

@[expose] public section

/-! The ordinary and free coordinates retained by the first
solve match the corrected trials at the prescribed anchors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)

variable (S : P.start.Return)
abbrev chosen := P.active.τ ∘ S.τ
theorem chosen_inc : StrictMono (P.chosen S) := P.active.inc.comp S.inc

theorem outer_hit : ∀ᶠ i in atTop, S.input (S.Y.box.atHit i) =
    (P.p (P.chosen S i),C.site.w (σ (P.chosen S i))) := by
  filter_upwards [S.anchor,(P.chosen_inc S).tendsto_atTop.eventually P.picked_pivot] with i hi hh
  have he := S.split (input_goes v) (S.Y.box.atHit i)
  rw [hi,position,← C.raised_put (input_goes v)] at he
  rw [(C.raisedAxis (input_goes v)).injective ((C.raisedAxis (input_goes v)).put_unpack
    ((C.raisedAxis (input_goes v)).put _))] at he
  exact Prod.ext he.symm ((congrArg (pivot C.C ∘ (C.upper v.W).original) hi).trans hh)

theorem outer_zero : ∀ᶠ i in atTop, r.value n (S.p (S.Y.box.atHit i)) = 0 :=
  (S.anchor.and ((P.chosen_inc S).tendsto_atTop.eventually P.exact_zero)).mono fun _ h =>
    (congrArg _ h.1).trans h.2

theorem outer_original : ∀ᶠ i in atTop, (C.upper v.W).original (S.p (S.Y.box.atHit i)) = X.box.atHit (σ (P.chosen S i)) :=
  (S.anchor.and ((P.chosen_inc S).tendsto_atTop.eventually P.projects)).mono fun _ h =>
    (congrArg _ h.1).trans h.2

theorem escape_width (h : S.Escape) :
    S.width ∘ S.Y.box.atHit =ᶠ[atTop] fun i => |C.site.w (σ (P.chosen S i))| :=
  (S.escape_width h).trans (((P.chosen_inc S).tendsto_atTop.eventually P.picked_pivot).mono fun _ hi => congrArg abs hi)

include hτ in
theorem width_ratio {e : Exponent (B.system.n+1)} (he : 0 < e) (h : S.Bounded e)
    (hμ : N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ)) :
    Tendsto (fun i => S.width (S.Y.box.atHit i) / B.chart.W.monomial e (B.box.atHit (τ (P.chosen S i)))) atTop (𝓝 1) := by
  rw [S.direct_width h]
  refine ((P.picked_width hτ he hμ).comp (P.chosen_inc S).tendsto_atTop).congr' ?_
  exact S.anchor.mono fun _ hi => congrArg (fun z => B.system.W.monomial e ((C.upper v.W).physical z) / _) hi.symm

abbrev outer_fields := insert S.width (pulled P.fields S.project)
theorem outer_field : F ∘ (C.upper v.W).original ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inl rfl,rfl⟩

include d w in
theorem outer_computed (hb : Core X.box.ranges X.graph.state) (q : s.E →L[ℝ] ℝ) :
    q ∘ r.value n ∘ S.p ∈ P.outer_fields S := .inr ⟨_,P.computed d w hb q,rfl⟩

include d w a hτ hv hu in
theorem outer_program (hb : Core X.box.ranges X.graph.state) (J : HitFloor)
    (hj : (J.pull hσ.tendsto_atTop).Visible N.r)
    (he : (J.pull (hσ.comp (P.chosen_inc S)).tendsto_atTop).Visible (S.width ∘ S.Y.box.atHit)) :
    Program K X J {F} S.Y (P.outer_fields S) (σ ∘ P.chosen S) ((C.upper v.W).original ∘ S.p) := by
  have ht := P.program d w hb hτ hv hu J hj
  have hs : Calculated P.top.chart (J.pull P.inc.tendsto_atTop) P.fields P.start.field := .input (.inl rfl)
  have hc := P.start.calculated (P.signed w a hτ hv hu) hs
  exact ht.append P.inc (S.program hc he)

end Hilbert16.Insertion.Vertex.Centre.Placement
