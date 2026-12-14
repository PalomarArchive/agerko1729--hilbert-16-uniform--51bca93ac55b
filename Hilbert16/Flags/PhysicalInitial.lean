module

public import Hilbert16.Flags.PhysicalInputs
public import Hilbert16.Flags.RegularInitial

@[expose] public section

/-! The canonical displacement calculus on every initial saturated system. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Complexify
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ComplexSpace := Fin (Module.finrank ℝ E) → ℂ

def realCoords : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv

def incline : E →L[ℝ] ComplexSpace E := ContinuousLinearMap.pi fun j =>
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j).comp (realCoords E).toContinuousLinearMap)

def extendMap (p : E →L[ℝ] ℝ) : ComplexSpace E →L[ℂ] ℂ :=
  ∑ i, (p ((realCoords E).symm (Pi.single i 1)) : ℂ) • ContinuousLinearMap.proj i

lemma extendMap_eq (p : E →L[ℝ] ℝ) (u : E) : extendMap E p (incline E u) = p u := by
  let L := p.comp (realCoords E).symm.toContinuousLinearMap
  have he : L (realCoords E u) = ∑ i, L (Pi.single i 1) * (realCoords E u i) := by
    nth_rw 1 [← sum_basis (realCoords E u)]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
    congr!
  have ht : L (realCoords E u) = p u := by simp [L]
  rw [← ht,he]
  simp [L,extendMap,incline]

variable {E}
lemma extend_local {F : E → ℝ} {y : E} (hf : AnalyticAt ℝ F y) :
    ∃ g : ComplexSpace E → ℂ, AnalyticAt ℂ g (incline E y) ∧ ∀ᶠ u in 𝓝 y, g (incline E u) = F u := by
  let P := realCoords E
  obtain ⟨g,hg,he⟩ := exists_local (hf.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply y))
  refine ⟨g,hg,?_⟩
  filter_upwards [P.continuous.continuousAt.tendsto.eventually he] with u hu
  rw [comp_apply,P.symm_apply_apply] at hu
  exact hu

end Hilbert16.Flags.Complexify

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

lemma prepared_ordinary : G.PreparedMap (incline B.Y) bg Prod.snd Prod.snd B.b := by
  intro p
  refine ⟨_,_,StrongValue.ordinary ((extendMap B.Y p).analyticAt _),Eventually.of_forall ?_,extendMap_eq B.Y p B.b⟩
  exact fun w => extendMap_eq B.Y p w.2

theorem standard_calculus (hd : G.W.Differential)
    (hb : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)) :
    G.Calculus (incline B.Y) bg Prod.snd := by
  refine calculus_of_linear _ ⟨(incline B.Y).analyticAt _,?_,hb⟩ G.prepared_ordinary hd
  refine .of_forall fun y => tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [tendsto_snd.eventually (eventually_eventually_nhds.mpr hs)] with w hw
  exact continuousAt_snd.eventually hw

end Hilbert16.Insertion.StateGraph

namespace Hilbert16.Insertion.System
open Flags Complexify Elimination
variable {α : Type} (D : System α)

def complexBG (i : Fin (D.n+1)) (t : ComplexSpace D.box.Y) :=
  extendMap D.box.Y (D.affine_bg i).choose t + ((D.affine_bg i).choose_spec.choose : ℂ)

lemma analytic_complexBG (i) (u) : AnalyticAt ℂ (D.complexBG i) u :=
  ((extendMap D.box.Y _).analyticAt _).add analyticAt_const

lemma complexBG_eq (i) (y : D.box.Y) : D.complexBG i (incline D.box.Y y) = D.bg i y := by
  rw [complexBG,extendMap_eq,bg,Complex.ofReal_add]

theorem physical_initial (ht : D.Total) :
    (StateGraph.initial D ht).Calculus (incline D.box.Y) D.complexBG Prod.snd :=
  (StateGraph.initial D ht).standard_calculus D.differential (Eventually.of_forall fun w i _ => D.complexBG_eq i w.2)

end Hilbert16.Insertion.System


