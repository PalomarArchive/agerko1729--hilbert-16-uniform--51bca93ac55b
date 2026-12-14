module

public import Hilbert16.Insertion.Plan.Extra
public import Hilbert16.Insertion.Plan.Compute

@[expose] public section

/-! The initial program computes the original equation, the outer width, every
rebuilt term and every coordinate of the supplemented system. -/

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

abbrev old_fields := pulled (P.outer_fields E.S) E.param.old
def fields : E.Y.fields := E.old_fields ∪ {f | ∃ u : s.E →L[ℝ] ℝ,u ∘ E.G = f}

theorem field : F ∘ E.back ∈ E.fields := .inl ⟨_,P.outer_field E.S,rfl⟩
theorem width_mem : E.size ∈ E.fields := .inl ⟨_,.inl rfl,rfl⟩
theorem term {f} (hf : C.UpTerm (input_goes v) f) : f ∘ E.y ∈ E.fields :=
  .inl ⟨_,.inr ⟨_,.inr ⟨_,hf,rfl⟩,rfl⟩,rfl⟩
theorem row (u : s.E →L[ℝ] ℝ) : u ∘ E.G ∈ E.fields := .inr ⟨u,rfl⟩

def coeff (u : s.E →L[ℝ] ℝ) : E.Y.box.Y →L[ℝ] ℝ :=
  (u.comp (lift b)).comp ((ContinuousLinearMap.snd ℝ E.S.Y.box.Y b.Extra).comp E.param.split.toContinuousLinearMap)

theorem loss_formula (u : s.E →L[ℝ] ℝ) :
    u ∘ E.loss = E.size^k * (E.coeff u ∘ Prod.snd) := by
  funext x
  exact map_smul u _ _

theorem identity (u : s.E →L[ℝ] ℝ) : u ∘ E.G = u ∘ r.value n ∘ E.y - u ∘ E.loss :=
  funext fun _ => u.map_sub _ _

theorem visible (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    (J.pull E.inc.tendsto_atTop).Visible (E.size ∘ E.Y.box.atHit) :=
  (hj.pull E.S.index_inc.tendsto_atTop).congr E.width.symm

include d w a hb hu in
theorem program (J : HitFloor) (hj : (J.pull hσ.tendsto_atTop).Visible L.r) :
    Program K X J {F} E.Y E.fields E.index E.back := by
  have he := (hj.pull E.S.index_inc.tendsto_atTop).congr (P.escape_width E.S E.escape).symm
  have h := P.outer_program d w a hb hu E.S J hj he
  have hp := h.append E.inc (E.param.program _ (P.outer_fields E.S))
  apply hp.after E.inc
  rintro f (hf|⟨u,rfl⟩)
  · exact .input hf
  let M := J.pull E.inc.tendsto_atTop
  have hs : Calculated E.Y.chart M E.old_fields E.size := .input ⟨_,.inl rfl,rfl⟩
  have hk : Calculated E.Y.chart M E.old_fields (E.size^k) := (Calculated.ring _ _ _).ring.pow_mem hs k
  have hh : Calculated E.Y.chart M E.old_fields (u ∘ r.value n ∘ E.y) :=
    .input ⟨_,P.outer_computed d w E.S hb u,rfl⟩
  rw [E.identity,E.loss_formula,sub_eq_add_neg]
  exact hh.add (hk.mul (.ordinary (E.coeff u))).neg

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
