module

public import Hilbert16.Insertion.Plan.Parameter

@[expose] public section

/-! In the supplemented chart the entire vector of equations vanishes at the anchors. -/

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


theorem loss_eq (x : E.Y.points) : b.eqv (E.loss x) = (0,E.size x^k • E.param.control x) := by
  rw [loss,map_smul,show b.eqv (lift b _) = (0,_) from b.eqv.apply_symm_apply _]
  exact Prod.ext (smul_zero _) rfl

theorem zero : E.G ∘ E.Y.box.atHit =ᶠ[atTop] 0 := by
  filter_upwards [E.S.index_inc.tendsto_atTop.eventually P.zero,E.S.anchor] with i hi hj
  let x := E.Y.box.atHit i
  change r.value n (E.y x) - E.loss x = 0
  apply sub_eq_zero.mpr
  apply b.eqv.injective
  rw [E.loss_eq]
  have ho : E.param.old x = E.S.Y.box.atHit i := E.param.hit i
  have he : E.param.control x = P.label E.S i := E.param.extra i
  change b.eqv (r.value n (E.S.p (E.param.old x))) = (0,E.S.width (E.param.old x)^k • E.param.control x)
  rw [ho,he,label,smul_inv_smul₀ (pow_ne_zero _ (E.S.pos _).ne'),hj]
  exact Prod.ext hi rfl

theorem exact_row {x : E.Y.points} (hx : E.G x = 0) : b.keep (r.value n (E.y x)) = 0 := by
  have he := congrArg b.eqv (sub_eq_zero.mp hx)
  rw [E.loss_eq] at he
  exact congrArg Prod.fst he

theorem extra_row {x : E.Y.points} (hx : E.G x = 0) :
    b.omitRow (r.value n (E.y x)) = E.size x^k • E.param.control x := by
  have he := congrArg b.eqv (sub_eq_zero.mp hx)
  rw [E.loss_eq] at he
  exact congrArg Prod.snd he

theorem rest_hit : E.M.project ∘ E.Y.box.atHit =ᶠ[atTop] P.p ∘ E.S.index := by
  filter_upwards [P.anchor E.S] with i hi
  change (E.S.added E.param).project (E.param.box.atHit i) = _
  rw [E.S.added_project E.param,ContinuousLinearMap.comp_apply,E.param.hit]
  exact congrArg Prod.fst hi

theorem height : E.S.height ∘ E.param.old ∘ E.Y.box.atHit =ᶠ[atTop] C.site.w ∘ E.index := by
  filter_upwards [P.anchor E.S] with i hi
  change E.S.height (E.param.old (E.param.box.atHit i)) = _
  rw [E.param.hit]
  exact congrArg Prod.snd hi

end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
