module

public import Hilbert16.Insertion.TransportChain

@[expose] public section

/-! Portability of each width used in the recursive construction. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination Flags Reexpansion
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))

theorem portable {K : GraphRules} (W : K.WidthRules) : P.slots.Portable K {P.T.width} := by
  intro I C H hg p t hp
  have hl := (P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) P.E.box.b).comp P.E.box.hits
  have hs := t.grows P.T.log_form hl
  let A : Addition I.sys.f P.E.f := P.T.add
  obtain ⟨J⟩ := transport_lift H A p P.graph.total t hp hs
  let Q := J.lift A
  obtain ⟨hq,hw,hf⟩ := W.insert H hg J.L Q
  let R : P.slots.Graph H (J := J.newPoint.copy) Q.graph :=
    { split := ContinuousLinearEquiv.refl ℝ Q.box.Y
      states q := Prod.ext (A.project_fill _ _) (A.take_fill _ _)
      goes := Q.goes }
  refine ⟨Q.σ,Q.inc,J.newPoint.copy,Q.box,Q.graph,hq,R,fun i => (Q.at_state i).trans (J.hit A i),
    Q.hit,hf,?_⟩
  intro u hu
  rw [Set.mem_singleton_iff] at hu
  rw [hu]
  have he : Q.T.width = P.T.width :=
    congrArg (fun f : Space P.E.f → ℝ => Real.exp ∘ (-f)) (J.width A)
  rw [← he]
  exact hw

end Hilbert16.Insertion.GraphLift
