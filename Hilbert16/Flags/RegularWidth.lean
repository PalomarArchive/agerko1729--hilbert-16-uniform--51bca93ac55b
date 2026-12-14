module

public import Hilbert16.Flags.RegularGraphPull
public import Hilbert16.Flags.LinkedScales
public import Hilbert16.Insertion.SignedSolve

@[expose] public section

/-! Width insertion and slope stability of the convergent signed algebra. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}

theorem GraphLift.graph_regular {w : ℕ → ℝ} (P : GraphLift G w) (h : G.Regular) : P.graph.Regular := by
  have hs := P.regular_state h
  refine ⟨StateGraph.differential_of_state (fun i _ => hs.map (P.E.bg_analytic i)) ?_,hs⟩
  intro i _
  let A := (P.E.affine_bg i).choose.comp P.T.add.fill
  let L := A.comp (ContinuousLinearMap.inl ℝ _ _)
  let M := A.comp (ContinuousLinearMap.inr ℝ _ _)
  let c := (P.E.affine_bg i).choose_spec.choose
  have hl := P.pull_derivatives ((h.2.map L.analyticAt).regular.derivatives h.1)
  have hm : AnalyticAt ℝ (fun y : P.box.Y => M y.2 + c) P.box.b :=
    ((M.analyticAt _).comp analyticAt_snd).add analyticAt_const
  refine (hl.add (Scales.Derivatives.ordinary P.graph.W hm)).congr (.of_forall fun z => ?_)
  change A (G.state (P.old z),0) + (A (0,z.2.2) + c) = A (G.state (P.old z),z.2.2) + c
  rw [← add_assoc,← map_add]
  simp

theorem regular_widthRules : regularRules.WidthRules where
  tame _ h := StateGraph.Regular.tame h
  slope := by
    intro B F h hb
    cases h with
    | intro G hg hf =>
      exact (StateGraph.Regular.tame hg).read (Scales.Regular.read hf G.scales_analytic hb)
  germ := fun h he => Scales.Regular.congr h he
  insert G h L P := ⟨P.graph_regular h,P.regular_width h,fun _ hf =>
    P.regular_pull.regular G.scales_analytic P.graph.scales_analytic hf⟩

end Hilbert16.Insertion

