module

public import Hilbert16.Insertion.ProgramModes
public import Hilbert16.Insertion.ApplyChannels

@[expose] public section

/-! Elimination from a calculus of explicitly recorded stages.
There is no realization hypothesis about maps outside the program. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)

def based (B : Box) (F : B.Scalar) :=
  ∃ (α : Type) (D : System α) (G : StateGraph D B), K.good G ∧ F ∈ K.algebra G.chart

variable {K} (W : K.WidthRules) (V : Feedback K)

def calculus : Calculus where
  eligible := based K
  normalized := based K
  first := by
    rintro B F ⟨α,D,G,hg,hf⟩
    rcases K.order G hg hf with hi|⟨⟨T⟩⟩
    · exact ⟨id,strictMono_id,Or.inl (identical_of_nearby hi)⟩
    have hn := (GraphRules.Signed.intro G hg hf).normalize T.order
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨α,D,G,hg,hn.mem⟩,G.W.same _ _,
      hn.differentiated.limits T.analytic T.limit,T.nonzero⟩⟩
  operations := by
    rintro B F ⟨α,D,G,hg,hf⟩ g A m _ _ _ he
    obtain ⟨S⟩ := (of hg).has_centre F A m hf he
    refine ⟨S.C,?_,?_⟩
    · intro σ hs _
      let J := S.sub σ hs
      exact ⟨α,D,J.H,J.good,(K.restrict Conditioned.records _ J.placed).1.mem⟩
    intro ht
    obtain ⟨T⟩ := transverse W V S ht
    obtain ⟨u,hu,hl⟩ := T.data.expanded.bounded T.bounded
    exact ⟨T.Y.box,T.E,T.R.field,u,T.range.dim,⟨_,_,T.Y.graph,T.Y.good,T.normal⟩,
      ⟨T.R.lift⟩,hl,⟨T.reference.comparison hu⟩⟩

include W V in
theorem exact (X : Vertex K) {F : X.box.Scalar} (hf : F ∈ K.algebra X.chart) : ¬ X.box.Isolated F :=
  (calculus W V).exact X.box F ⟨_,_,X.graph,X.good,hf⟩

end Hilbert16.Insertion.Vertex

namespace Hilbert16.Interior.Bridge
open Elimination Insertion

theorem initial_of_programs {R : Rings} (K : GraphRules) (W : K.WidthRules) (V : Vertex.Feedback K)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  intro n z C g hg
  obtain ⟨ha,hb⟩ := h C
  exact ⟨id,strictMono_id,g,Or.inr ⟨Vertex.calculus W V,_,_,baseGraph C,ha,hb hg⟩,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩

end Hilbert16.Interior.Bridge
