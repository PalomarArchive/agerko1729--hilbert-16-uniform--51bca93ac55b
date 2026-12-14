module

public import Hilbert16.Insertion.Plan.Rates
public import Hilbert16.Insertion.First.Weight
public import Hilbert16.Insertion.Adjusted

@[expose] public section

/-! The independent inputs in a partial placement satisfy the replay estimates. -/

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


theorem adjusted : C.Adjusted (input_goes v) t E.M E.N E.y E.z (k:ℝ) := by
  have ht := E.S.index_inc.tendsto_atTop
  refine ⟨E.S.onto.comp E.param.free.surjective,?_,E.S.arrives.comp E.param.goes,
    E.S.presence.comp (.linear E.param.old) E.param.goes,?_,?_,E.pivot_rates,(input_goes v).comp ht,?_,E.shift,?_⟩
  · intro z
    change _ = (E.S.added E.param).project z
    rw [E.S.added_project]
    exact E.S.split (input_goes v) _
  · exact fun a => E.S.mu_joint a (E.param.program E.N ∅)
  · refine ⟨1,?_⟩
    filter_upwards [E.height,ht.eventually P.width] with i hi hw
    change |(pivot t ∘ E.y) (E.Y.box.atHit i)| ≤ 1 * L.r (E.S.index i)
    rw [E.pivot_eq,one_mul]
    exact ((congrArg abs hi).trans hw).le
  · filter_upwards [ht.eventually P.free,E.rest_hit] with i hi hj
    exact hi.symm.trans (congrArg (v.W.project ∘ Prod.fst) hj.symm)
  obtain ⟨x,hx⟩ := P.small
  refine ⟨x,?_⟩
  filter_upwards [ht.eventually hx,E.position] with i hi he
  change ‖(C.upper v.W).physical ((E.y ∘ E.Y.box.atHit) i) - _‖ ≤ _
  rw [he]
  exact hi

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
