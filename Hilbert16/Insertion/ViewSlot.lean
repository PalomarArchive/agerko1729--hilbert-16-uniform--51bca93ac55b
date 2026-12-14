module

public import Hilbert16.Insertion.ViewExtend

@[expose] public section

/-! Keeping the extra input of a new width slot while
reconstructing all previous coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) {J : HitFloor} (P : GraphLift X.graph (clock J))
  (hP : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth))

abbrev slotW := v.W.widen (SlotTower.one P)

def slotInputs : ((Vertex.of hP).points × v.W.Inputs) →L[ℝ] (v.slotW P).Inputs :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1.1,z.2.2.1,(z.2.2.2.1,z.1.2.2),z.2.2.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

def slotP (z : (Vertex.of hP).points) := v.slotInputs P hP (z,v.p (P.old z))

include hv
theorem slot_drop : (v.W.slot (.one P)).drop ∘ v.slotP P hP =ᶠ[P.box.nearby] v.p ∘ P.old := by
  filter_upwards [(Program.slot X L U P hP hv).reads.nearby.eventually v.agree] with z hz
  exact Prod.ext ((congrArg Prod.fst (P.square z)).trans (congrArg Prod.fst hz).symm) rfl

theorem slot_agree : (v.slotW P).physical ∘ v.slotP P hP =ᶠ[P.box.nearby] P.graph.push := by
  have h := (Program.slot X L U P hP hv).reads.nearby.eventually v.agree
  filter_upwards [h,v.slot_drop P hP hv] with z hz he
  refine Prod.ext rfl ?_
  change P.T.add.fill (v.W.state ((v.W.slot (.one P)).drop (v.slotP P hP z)),z.2.2) = P.T.add.fill (X.graph.state (P.old z),z.2.2)
  exact congrArg (fun y => P.T.add.fill (y,z.2.2)) ((congrArg v.W.state he).trans (congrArg Prod.snd hz))

theorem slot_goes : Tendsto (v.slotP P hP) P.box.ranges ((v.slotW P).ranges ((v.c.1,P.box.b.2),v.c.2)) := by
  have ht := v.goes.comp P.goes
  have ho := tendsto_snd.comp ht
  have hf := (continuous_snd.tendsto _).comp ho
  have he := v.next_address (Y := Vertex.of hP) (v.W.slot (.one P)) (v.slot_drop P hP hv)
  have hx : Tendsto (fun z : (Vertex.of hP).points => z.1) P.box.ranges (v.slotW P).free := by
    refine tendsto_inf.mpr ⟨tendsto_fst.mono_right P.E.box.thick.hx,tendsto_comap_iff.mpr ?_⟩
    exact (tendsto_fst.comp ((v.W.goes v.c).comp ht)).congr'
      ((he.symm.fun_comp Prod.fst).filter_mono P.box.ranges_le_nearby)
  have hs : Tendsto (fun z : (Vertex.of hP).points => z.2.2) P.box.ranges (𝓝 P.box.b.2) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  exact hx.prodMk (((continuous_fst.tendsto _).comp ho).prodMk_nhds
    ((((continuous_fst.tendsto _).comp hf).prodMk_nhds hs).prodMk_nhds ((continuous_snd.tendsto _).comp hf)))

def slot : View B S (Vertex.of hP) (L.pull P.inc.tendsto_atTop) (insert P.liftWidth (pulled U P.old)) where
  W := v.slotW P
  p := v.slotP P hP
  c := ((v.c.1,P.box.b.2),v.c.2)
  goes := v.slot_goes P hP hv
  agree := v.slot_agree P hP hv
  trace := v.carry_trace (Program.slot X L U P hP hv).reads (v.W.slot (.one P))
    (v.slot_drop P hP hv) (v.slotInputs P hP) rfl
  recover := (v.recover.comp (v.W.slotOrd (.one P))).prod
    (LinearMap.toContinuousLinearMap
      { toFun := fun z : (v.slotW P).Ord => z.2.1.2, map_add' _ _ := rfl, map_smul' _ _ := rfl })
  offset := (v.offset,0)
  restored z := Prod.ext (v.restored (P.old z)) (add_zero _)
  terms := by
    rintro _ (rfl|⟨f,hf,rfl⟩)
    · have hu : P.T.width ∘ (v.slotW P).physical ∈ (v.slotW P).ring S :=
        RawTerm.input (.inl (.inr ⟨P.T.width,.inr rfl,rfl⟩))
      exact (Cleared.from_base hu).congr ((v.slot_agree P hP hv).fun_comp P.T.width)
    exact v.carry (Program.slot X L U P hP hv).reads (v.W.slot (.one P)) (v.slot_drop P hP hv) (v.terms f hf)

end View
end Hilbert16.Insertion
