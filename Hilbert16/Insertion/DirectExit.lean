module

public import Hilbert16.Insertion.TerminalMass
public import Hilbert16.Insertion.Direct

@[expose] public section

/-! A width promotion at an immediate exit of the centre recursion. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {A : B.Axis} {F : B.Scalar}
  {m : ℕ} (C : A.Contacts F m) {H : StateGraph D A.rest}

theorem StateGraph.aligned (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
    (a : Exponent (D.n+1)) : H.W.monomial a =ᶠ[A.rest.ranges] G.W.monomial a ∘ StateGraph.embed C := by
  rw [H.mono,G.mono]
  exact (he.filter_mono A.rest.ranges_le_nearby).fun_comp (D.W.monomial a)

namespace GraphRules.WidthRules
variable {K : GraphRules} (W : K.WidthRules)
include W

set_option maxHeartbeats 800000 in
theorem direct {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
    (hs : K.Placed S) {L : HitFloor} (hw : L.Visible S.w) (ht : S.Direct) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  cases hs with
  | @intro α D B G hg F hf A m C H hh hc he hT =>
    let S : Site G.chart F A m := ⟨C,_,H.W⟩
    obtain ⟨P,V,_,hV⟩ := promote C W hg hf (L := S.floor hw) .rfl
    have hv : L.Visible (G.chart.values (pivot C)) :=
      hw.congr (Eventually.of_forall fun i => (read_pivot C i).symm)
    have hp : K.Pull G.chart V.H.chart V.change := (hV.2 L hv).2
    refine GraphSolution.promotion (S := S) V W hg hf ?_ hp
    rcases ht with hi | ⟨a,c,ha,hr,ht⟩
    · exact GraphSolution.identical V hi
    have hb := W.slope (Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)
    refine GraphSolution.principal (S := S) V (W.tame G hg) hb ha (c := c) ?_ ?_
    · refine hr.congr' ?_
      filter_upwards [StateGraph.aligned C he a] with z hz
      exact congrArg (C.H z / ·) hz
    refine ht.congr' ?_
    filter_upwards [A.rest.hits.eventually (StateGraph.aligned C he a)] with i hi
    exact congrArg (· / A.w F m i ^ (2*m.factorial)) hi

end GraphRules.WidthRules
end Hilbert16.Insertion
