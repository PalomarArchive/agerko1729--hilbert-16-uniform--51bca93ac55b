module

public import Hilbert16.Flags.Intrinsic.Fields
public import Hilbert16.Insertion.Parameter

@[expose] public section

/-! The three changes of free inputs preserve every earlier node
before the solved state is substituted. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags StateGraph
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)

def StateGraph.enlargeSub (σ : ℕ → ℕ) (hs : StrictMono σ) : G.Enlarges (G.sub σ hs) where
  first := ContinuousLinearMap.id ℝ _
  second := id
  fill := Prod.snd
  affine := .ident
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl

def Parameter.enlarge (P : Parameter) : G.Enlarges (P.graph G) where
  first := ContinuousLinearMap.id ℝ _
  second := Prod.fst
  fill := Prod.snd
  affine := .fst
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl

lemma Parameter.generated (P : Parameter) {f : B.Scalar} (hf : f ∈ G.chart.generated.full) :
    f ∘ P.old B ∈ (P.graph G).chart.generated.full :=
  ((P.enlarge G).keep (fun u hu => ⟨u,hu,rfl⟩)).pull hf

variable {G} {w : ℕ → ℝ} (P : GraphLift G w)
def GraphLift.enlarge : G.Enlarges P.graph where
  first := P.fst
  second := Prod.fst
  fill z := P.T.add.fill (z.2,z.1.2)
  affine := .fst
  reshape := (Affine.linear P.T.add.fill).comp (Affine.snd.pair (Affine.snd.comp Affine.fst))
  inputs := P.inputs
  base := rfl
  index := P.T.index
  nodes i x v y := by
    have he : P.T.old (x,P.T.add.fill (y,v.2)) = (G.free (P.fst x),y) :=
      Prod.ext (G.free.apply_symm_apply _).symm (P.T.add.project_fill _ _)
    change _ = P.E.node (P.T.index i) (x,P.T.add.fill (y,v.2))
    rw [← P.T.exact_node,comp_apply,P.R.exact_node,he]
  track := .rfl

lemma GraphLift.generated {f : B.Scalar} (hf : f ∈ G.chart.generated.full) :
    f ∘ P.old ∈ P.graph.chart.generated.full :=
  (P.enlarge.keep (fun u hu => ⟨u,hu,rfl⟩)).pull hf

end Hilbert16.Insertion
