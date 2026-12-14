module

public import Hilbert16.Insertion.ProgramPlan

@[expose] public section

/-! A simple solve of the pivot with a dominating inserted
height gives a recorded return. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
  (S : X.Centre F A m) (W : K.WidthRules) {L : HitFloor}

theorem pivot_slope (W : K.WidthRules) : BoundedSlope X.box.ranges (pivot S.C) :=
  W.slope (.intro X.graph X.good (K.jet X.graph X.good S.field (m-1) A.dir)) (bounded_of_limit (A.root_contact S.C).base)

include W

theorem insert_height (hw : L.Visible S.site.w) :
    ∃ (P : GraphLift X.graph (clock (S.site.floor hw))) (V : GraphSolution P A (pivot S.C)),
      K.good V.H ∧ K.Section P.graph V.H V.C ∧ K.Pull X.chart V.H.chart V.change := by
  have ht := A.root_contact S.C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet X.graph X.good S.field (m-1) A.dir
  have hl : (S.site.floor hw).r =ᶠ[atTop] fun i => |pivot S.C (X.box.atHit i)| :=
    Eventually.of_forall fun i => congrArg abs (read_pivot S.C i).symm
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (pivot S.C ∘ X.box.atHit) _ hl
  obtain ⟨V,hg,hk,hp⟩ := W.solution_full X.good hp P ht.base hc hd' hε hs
  exact ⟨P,V,hg,hk,hp⟩

set_option maxHeartbeats 700000 in
theorem dominant {P : GraphLift X.graph (clock L)} (V : GraphSolution P A (pivot S.C))
    (hg : K.good V.H) (ht : K.Section P.graph V.H V.C) (hp : K.Pull X.chart V.H.chart V.change)
    (hm : GraphSolution.Dominates (S := S.site) V) : Nonempty (X.Result F) := by
  have ha := W.tame X.graph X.good
  have hb := S.pivot_slope W
  have he := GraphSolution.same_change S.C V
  have hr := GraphSolution.range S.C V
  have hu : V.H.chart.Monomial (F ∘ (GraphSolution.calibrated S.C V).project) :=
    Axis.Calibrated.promoted (S := V.H.chart) (R' := GraphSolution.calibrated S.C V) hr V.monomial one_ne_zero (GraphSolution.transverse S.C V) hm
  have hv {U : HitFloor} (hw : U.Visible (X.chart.values F)) :=
    GraphSolution.height_cost (S := S.site) V hm hw
  refine ⟨of hg,V.change,⟨V.compatible,fun U hw => ⟨?_,hp⟩⟩,?_,?_⟩
  · exact ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,V.forward ha hb,
      V.controls ha hb (P.axis A).rest.hits (hv hw)⟩
  · exact hu.congr ((((P.axis A).rest.slice_limit _).eventually
      (he.filter_mono (P.axis A).rest.ranges_le_nearby)).mono fun _ h => congrArg F h)
  intro U hw
  have hf : Calculated X.chart U {F} F := .input rfl
  have h := V.program W X.good hg ht {F} (hf.pivot S.C (K.analytic _ X.good S.field))
    (V.width_visible (X := X) (hv hw))
  exact h.restrict (empty_subset _)

theorem direct (hw : L.Visible S.site.w) (ht : S.site.Direct) : Nonempty (X.Result F) := by
  obtain ⟨P,V,hg,hs,hp⟩ := S.insert_height W hw
  refine S.dominant W V hg hs hp ?_
  rcases ht with hi | ⟨a,c,ha,hr,hh⟩
  · exact GraphSolution.identical V hi
  refine GraphSolution.principal (S := S.site) V (W.tame X.graph X.good) (S.pivot_slope W) ha (c := c) ?_ ?_
  · refine hr.congr' ?_
    filter_upwards [StateGraph.aligned S.C S.agree a] with z hz
    exact congrArg (S.C.H z / ·) hz
  refine hh.congr' ?_
  filter_upwards [A.rest.hits.eventually (StateGraph.aligned S.C S.agree a)] with i hi
  exact congrArg (· / A.w F m i ^ (2*m.factorial)) hi

end Hilbert16.Insertion.Vertex.Centre
