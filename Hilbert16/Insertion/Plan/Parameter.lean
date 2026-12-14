module

public import Hilbert16.Insertion.Plan.Pick
public import Hilbert16.Insertion.ParamBlock
public import Hilbert16.Insertion.First.Setup

@[expose] public section

/-! The omitted rows label a finite-dimensional bounded parameter block. -/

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

variable (S : P.start.Return)

def label (i : ℕ) := (S.width (S.Y.box.atHit i)^k)⁻¹ • b.omitRow (r.value n (S.p (S.Y.box.atHit i)))

theorem label_zero (he : S.Escape) : Tendsto (P.label S) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (S.small.comp S.Y.box.hits)
  filter_upwards [P.escape_width S he,S.anchor,S.index_inc.tendsto_atTop.eventually P.residual] with i hi hj hh
  have hp := pow_pos (S.pos (S.Y.box.atHit i)) k
  rw [label,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,hj]
  change _ ≤ S.width (S.Y.box.atHit i)^k * S.width (S.Y.box.atHit i)
  rw [← pow_succ,show S.width (S.Y.box.atHit i) = L.r (S.index i) from hi]
  exact hh

structure Augment where
  S : P.start.Return
  escape : S.Escape
  param : AddParams S.Y.graph S.Y.good (P.label S)

include d w a hb hu in
theorem augment : Nonempty P.Augment := by
  obtain ⟨S,he⟩ := P.escape d w a hb hu
  obtain ⟨T⟩ := AddParams.build a S.Y.good (P.label_zero S he)
  exact ⟨S,he,T⟩

namespace Augment
variable {P} (E : P.Augment)
abbrev Y := Vertex.of E.param.good
abbrev M := E.S.added E.param
abbrev y := E.S.p ∘ E.param.old
abbrev z := input v ∘ E.S.index
abbrev N := L.pull E.S.index_inc.tendsto_atTop
abbrev index := σ ∘ E.S.index
abbrev inc : StrictMono E.index := hσ.comp E.S.index_inc
abbrev back := E.S.original ∘ E.param.old
abbrev size := E.S.width ∘ E.param.old

def lift (b : RowSplit s.E) : b.Extra →L[ℝ] s.E :=
  b.eqv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ b.Exact b.Extra)

def loss (x : E.Y.points) := E.size x ^ k • lift b (E.param.control x)
def G := r.value n ∘ E.y - E.loss

theorem width : E.size ∘ E.Y.box.atHit =ᶠ[atTop] E.N.r :=
  EventuallyEq.trans (.of_forall fun i => congrArg E.S.width (E.param.hit i)) (P.escape_width _ E.escape)

theorem position : E.y ∘ E.Y.box.atHit =ᶠ[atTop] P.position ∘ E.S.index :=
  EventuallyEq.trans (.of_forall fun i => congrArg E.S.p (E.param.hit i)) E.S.anchor

theorem hit : E.back ∘ E.Y.box.atHit =ᶠ[atTop] X.box.atHit ∘ E.index :=
  (E.position.fun_comp (C.upper v.W).original).trans (E.S.index_inc.tendsto_atTop.eventually P.projects)

end Augment
end Partial
end Hilbert16.Insertion.Vertex.Centre
