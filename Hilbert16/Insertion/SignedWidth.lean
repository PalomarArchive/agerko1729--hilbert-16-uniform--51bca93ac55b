module

public import Hilbert16.Insertion.ZeroCentre

@[expose] public section

/-! Stability properties of a signed algebra needed for width insertion. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Reexpansion
variable (K : GraphRules)

structure WidthRules : Prop where
  tame : ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → G.Tame
  slope : ∀ {B F}, K.Signed B F → B.box.BoundedValues F → BoundedSlope B.box.ranges F
  germ : ∀ {B : Chart} {F H}, F ∈ K.algebra B → F =ᶠ[B.box.nearby] H → H ∈ K.algebra B
  insert : ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → ∀ (L : HitFloor) (P : GraphLift G (clock L)),
    K.good P.graph ∧ P.liftWidth ∈ K.algebra P.graph.chart ∧
      ∀ f ∈ K.algebra G.chart, f ∘ P.old ∈ K.algebra P.graph.chart

namespace WidthRules
variable {K} (W : K.WidthRules) {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  (hg : K.good G) {F : B.Scalar} (hf : F ∈ K.algebra G.chart)
  {A : B.Axis} {c : ℝ}
include W hg hf

theorem simple_graph (C : A.Simple F) (hz : Tendsto F B.ranges (𝓝 0))
    (hc : c ≠ 0) (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    ∃ H : StateGraph D A.rest, K.good H ∧ H.c = G.c ∧ H.free = G.free ∧
      H.push =ᶠ[A.rest.nearby] G.push ∘ ZeroGraph.embed C ∧
      ∀ f ∈ K.algebra G.chart, f ∘ ZeroGraph.embed C ∈ K.algebra H.chart := by
  obtain ⟨g,_,hl⟩ := (Signed.intro G hg hf).differentiated.bounded (Box.bounded_of_limit hz)
  obtain ⟨T⟩ := Square.contacts hl hz hc hd
  obtain ⟨H,hh,hhc,hen,hpull⟩ := K.lower G hg ((K.algebra _).mul_mem hf hf) T
  have he := Square.agree C T hl.analytic
  have hu := hen.trans (he.fun_comp G.push)
  exact ⟨H,hh,hhc,Square.free_eq C G H hu,hu,fun f h => W.germ (hpull f h) (he.fun_comp f)⟩

theorem target {L : HitFloor} (P : GraphLift G (clock L)) (ε : ℝ) :
    P.variableTarget F ε ∈ K.algebra P.graph.chart := by
  obtain ⟨hu,hw,ht⟩ := W.insert G hg L P
  have he := K.ordinary P.graph hu (g := fun _ => ε) analyticAt_const
  exact (K.algebra _).sub_mem (ht _ hf) ((K.algebra _).mul_mem he hw)

end WidthRules
end Hilbert16.Insertion.GraphRules
