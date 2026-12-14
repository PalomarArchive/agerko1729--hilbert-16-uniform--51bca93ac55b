module

public import Hilbert16.Insertion.PivotLift
public import Hilbert16.Insertion.RecordGerm

@[expose] public section

/-!
# A direct promotion from a uniform coefficient comparison

The sign is included in the radius. Only the even
power of that radius occurs in the mass comparison.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphSolution
open Elimination Box Reexpansion
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  {α : Type} {D : System α} {G : StateGraph D B} {L : HitFloor} {P : GraphLift G (clock L)}
  {S : Site G.chart F A m} (V : GraphSolution P A (pivot S.C))

def Dominates : Prop :=
  Tendsto (fun q => S.C.H (P.lower A ((P.axis A).rest.slice q)) / V.height ((P.axis A).rest.slice q)^(2*m.factorial))
    (P.axis A).rest.slices (𝓝 0)

theorem dominant_cost {C : A.Contacts F m} {J : Box} {R : Axis.Calibrated C J}
    (h : R.Range) (hw : Tendsto (fun t => (R.inputs t).2 / R.width (J.slice t)) J.slices (𝓝 1))
    (hm : Tendsto (fun q => C.H (R.inputs q).1 / R.width (J.slice q)^(2*m.factorial)) J.slices (𝓝 0))
    (ht : Tendsto (R.width ∘ J.atHit) atTop (𝓝 0)) {U : HitFloor} (hU : U.Visible (F ∘ B.atHit)) :
    (U.pull R.inc.tendsto_atTop).Visible (R.width ∘ J.atHit) := by
  obtain ⟨c,_,hc⟩ := Axis.Calibrated.stable_dominant h one_ne_zero hw hm
  have hh : Tendsto (R.field ∘ J.atHit) atTop (𝓝 c) := hc.comp (tendsto_id.prodMk J.hy)
  have hv : (U.pull R.inc.tendsto_atTop).Visible (fun i => R.width (J.atHit i)^m) := by
    refine (hU.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
    exact R.atHits.mono fun _ h => h.trans (mul_comm _ _)
  exact hv.of_pow (by have := C.order; omega) ht

theorem height_cost (hm : V.Dominates) {U : HitFloor} (hU : U.Visible (G.chart.values F)) :
    (U.pull P.inc.tendsto_atTop).Visible (pivot S.C ∘ V.project ∘ (P.axis A).rest.atHit) := by
  let J := (P.axis A).rest
  have ht : Tendsto (V.height ∘ J.atHit) atTop (𝓝 0) := tendsto_snd.comp (V.large.comp J.hits)
  have hh : (U.pull P.inc.tendsto_atTop).Visible (V.height ∘ J.atHit) :=
    dominant_cost (range S.C V) (transverse S.C V) hm ht hU
  exact hh.congr ((J.hits.eventually V.same).mono fun _ h => h.self_of_nhds.symm)

variable {K : GraphRules} (W : K.WidthRules) (hg : K.good G) (hf : F ∈ K.algebra G.chart)

include W hg hf in
theorem promotion (hm : V.Dominates) (hp : K.Pull G.chart V.H.chart V.change) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  have ha := W.tame G hg
  have hb := W.slope (GraphRules.Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
    (Box.bounded_of_limit (A.root_contact S.C).base)
  have ht : (K.records Conditioned.records).Valid G.chart V.H.chart V.change F := by
    refine ⟨V.compatible,fun U h => ⟨?_,hp⟩⟩
    exact ⟨P.solved_rank A,V.goes,⟨P.fst,fun _ => rfl⟩,V.analytic,V.forward ha hb,
      V.controls ha hb (P.axis A).rest.hits (V.height_cost hm h)⟩
  have hu := W.valid_germ (S := (range S.C V).change) ht rfl (fun _ => rfl) (same_change S.C V)
  exact ⟨⟨V.H.chart,calibrated S.C V,range S.C V,hu,V.monomial,1,one_ne_zero,transverse S.C V,hm⟩⟩

end Hilbert16.Insertion.GraphSolution
