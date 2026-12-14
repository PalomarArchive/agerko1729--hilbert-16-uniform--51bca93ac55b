module

public import Hilbert16.Insertion.View

@[expose] public section

/-! The initial presentation and the map back to its coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (B)

def includeStart : B.points →L[ℝ] (Workspace.start B).Inputs :=
  B.graph.free.toContinuousLinearMap.prodMap (ContinuousLinearMap.inl ℝ _ _)

theorem include_project (z) : (Workspace.start B).original (includeStart B z) = z :=
  Prod.ext (B.graph.free.symm_apply_apply _) rfl

def start (S : B.fields) (L : HitFloor) : View B S B L S where
  W := Workspace.start B
  p := includeStart B
  c := 0
  goes := by
    have ht : Tendsto B.graph.free B.box.free (Workspace.start B).free :=
      tendsto_inf.mpr ⟨B.graph.inputs.mono_right B.system.box.thick.hx,
        tendsto_comap_iff.mpr (tendsto_id.congr' (Eventually.of_forall fun _ => (B.graph.free.symm_apply_apply _).symm))⟩
    exact (ht.comp tendsto_fst).prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  agree := Eventually.of_forall fun z => Prod.ext rfl (congrArg B.graph.state (include_project B z))
  trace := Cleared.ChartTrace.initial (fun c => RawTerm.const c) _
  recover := ContinuousLinearMap.fst ℝ _ _
  offset := 0
  restored _ := add_zero _
  terms f hf := by
    have hp : f ∘ (Workspace.start B).original ∈ (Workspace.start B).ring S :=
      RawTerm.input (.inl (.inl (.inl ⟨f,hf,rfl⟩)))
    exact (Cleared.from_base hp).congr (Eventually.of_forall fun z => congrArg f (include_project B z))

variable {B} (v : View B S X L U)

def address := v.W.original ∘ v.p

theorem start_address : (start B S L).address = id := funext (include_project B)

def sub (σ : ℕ → ℕ) (hs : StrictMono σ) : View B S (X.sub σ hs) (L.pull hs.tendsto_atTop) U := by
  have hr := (Program.sub X L U σ hs).reads
  have hu {f} (hf : Cleared (D := X.chart) (v.W.ring S) L v.p f) :
      Cleared (D := (X.sub σ hs).chart) (v.W.ring S) (L.pull hs.tendsto_atTop) v.p f :=
    hf.pull hr.nearby (hr.preserves (L.pull hs.tendsto_atTop).visible_r)
  exact ⟨v.W,v.p,v.c,v.goes,v.agree,⟨v.trace.analytic,fun a u => hu (v.trace.coordinates a u)⟩,
    v.recover,v.offset,v.restored,fun f hf => hu (v.terms f hf)⟩

end View
end Hilbert16.Insertion
