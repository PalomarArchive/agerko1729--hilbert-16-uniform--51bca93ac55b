module

public import Hilbert16.Insertion.ViewExtend

@[expose] public section

/-! Retaining a bounded parameter as an independent coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U) (P : Parameter) (hP : K.good (P.graph X.graph))

def paramInputs : ((Vertex.of hP).points × v.W.Inputs) →L[ℝ] v.W.parameter.Inputs :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

def paramP (z : (Vertex.of hP).points) := v.paramInputs P hP (z,v.p (P.old X.box z))

def parameter : View B S (Vertex.of hP) (L.pull P.inc.tendsto_atTop) (pulled U (P.old X.box)) where
  W := v.W.parameter
  p := v.paramP P hP
  c := (v.c.1,v.c.2,P.c)
  goes := by
    have ht := v.goes.comp (P.goes X.box)
    have ho := tendsto_snd.comp ht
    have hf := (continuous_snd.tendsto _).comp ho
    exact (tendsto_fst.comp ht).prodMk (((continuous_fst.tendsto _).comp ho).prodMk_nhds
      (((continuous_fst.tendsto _).comp hf).prodMk_nhds (((continuous_snd.tendsto _).comp hf).prodMk_nhds (P.values X.box))))
  agree := (Program.param X L U P hP).reads.nearby.eventually v.agree
  trace := v.carry_trace (Program.param X L U P hP).reads v.W.param .rfl (v.paramInputs P hP) rfl
  recover := (v.recover.comp v.W.paramOrd).prod
    (LinearMap.toContinuousLinearMap
      { toFun := fun z : v.W.parameter.Ord => z.2.2.2, map_add' _ _ := rfl, map_smul' _ _ := rfl })
  offset := (v.offset,0)
  restored z := Prod.ext (v.restored (P.old X.box z)) (add_zero _)
  terms := by
    rintro _ ⟨f,hf,rfl⟩
    exact v.carry (Program.param X L U P hP).reads v.W.param .rfl (v.terms f hf)

end View
end Hilbert16.Insertion
