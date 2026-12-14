module

public import Hilbert16.Flags.RealForward

@[expose] public section

/-! At the incoming anchor the free coordinates follow a
continuous real path through the scale readings. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Layout Complexify Transfer
variable {α : Type} (D : System α)

def freeNumber (i : ↥D.f.free) : Fin (D.n+1) :=
  D.M.index.symm ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩

lemma freeNumber_spec (i : ↥D.f.free) : D.M.scale (D.freeNumber i) = i.val := by
  simp [Layout.scale,freeNumber]

lemma freeNumber_free (i : ↥D.f.free) : ¬ D.M.dep (D.freeNumber i) := by
  change D.M.scale (D.freeNumber i) ∉ D.f.dependent
  rw [freeNumber_spec]
  exact (Finset.mem_sdiff.mp i.property).2

lemma freeNumber_index {i : Fin (D.n+1)} (hi : ¬D.M.dep i) : D.freeNumber (D.index hi) = i := by
  exact D.M.index.symm_apply_apply i

def axisFree (a : α) (u : ℝ) : X D.f :=
  fun i => Real.exp (D.M.realPath a (fun _ _ => 0) (D.freeNumber i) u)

lemma axisFree_eq {Y : Type} (bg : Fin (D.n+1) → Y → ℂ) (a : α) (u : ℝ) (y : Y)
    {i : Fin (D.n+1)} (hi : ¬ D.M.dep i) :
    (D.M.jointPoint bg a (u,y)).1 i = D.axisFree a u (D.index hi) := by
  simp only [axisFree,freeNumber_index,ofReal_exp,jointPoint,D.M.jointPath_free hi (fun _ _ => 0),comp_apply]
  rw [D.M.path_real u (by simp)]

lemma axisFree_origin : ∀ᶠ a in map D.x atTop,
    D.axisFree a 0 = (read D.f a).1 ∧ ContinuousAt (D.axisFree a) 0 := by
  have hb : D.M.Holo 0 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [D.M.eventually_ready,D.M.holomorphic_strip 0 0 0 (Fin.last D.n)] with a ha he
  constructor
  · funext i
    let b := fun j (_ : ℂ) => (D.M.background j a:ℂ)
    have he := (D.M.free_path_independent a (fun _ _ => 0) b 0 (D.freeNumber_free i)).trans
      (D.M.path_anchor ha (fun _ _ => rfl) _)
    change Real.exp (D.M.path a _ _ 0).re = i.val a
    rw [he,ofReal_re,show D.M.anchorLog (D.freeNumber i) a = Real.log (D.M.scale (D.freeNumber i) a) from rfl,
      Real.exp_log (ha.positive _),freeNumber_spec]
  refine continuousAt_pi.mpr fun i => ?_
  have hh := (he _ hb 0 (by simp) 0 (by simp)).2.2 _ (Fin.le_last (D.freeNumber i))
  rw [point_zero] at hh
  exact (Real.continuous_exp.continuousAt.comp (continuous_re.continuousAt.comp (hh.continuousAt.comp continuous_ofReal.continuousAt)))

end Hilbert16.Insertion.System

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

def AdmitsAnchors := Tendsto (fun a => G.free.symm (read D.f a).1) (map D.x atTop) B.free

theorem initial_admits (h : D.Total) : (initial D h).AdmitsAnchors :=
  tendsto_map'_iff.mpr D.box.hx

lemma axisFree_joint (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) (a : α) (u : ℝ) (y : B.Y) :
    D.M.jointPoint bg a (u,incline B.Y y) = D.M.rebuild bg (G.inputsCLM (G.free.symm (D.axisFree a u),y)) := by
  refine (D.M.joint_balanced _ _ _).unique (D.M.rebuild_balanced _ _) rfl (fun i hi => ?_)
  rw [D.axisFree_eq _ _ _ _ hi]
  simp only [Layout.rebuild,D.M.regenerated_free _ hi]
  simp only [inputsCLM,ContinuousLinearMap.prod_apply,ContinuousLinearMap.pi_apply,dite_eq_right hi,ContinuousLinearMap.comp_apply]
  change _ = (G.free (G.free.symm _) _ : ℂ)
  rw [G.free.apply_symm_apply]

variable {G} (h : G.Linked bg) {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
include h

theorem Linked.incoming (ht : G.AdmitsAnchors) (hf : F ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) :
    D.M.incoming (realCoords B.Y B.b) bg F := by
  let R := realCoords B.Y
  have hs : Tendsto R.symm (𝓝 (R B.b)) (𝓝 B.b) := by simpa only [R.symm_apply_apply] using R.symm.continuous.tendsto (R B.b)
  have he := (ht.prodMap hs).eventually (eventually_bind.mp ((h.test_rebuild.fun_comp F).trans hf))
  filter_upwards [he,tendsto_fst.eventually D.axisFree_origin] with p he hp
  have ha : ContinuousAt (fun u => (G.free.symm (D.axisFree p.1 u),R.symm p.2)) 0 :=
    (G.free.symm.continuous.continuousAt.comp hp.2).prodMk continuousAt_const
  have hb := ha.tendsto
  rw [hp.1] at hb
  have hi : Complexify.lift p.2 = incline B.Y (R.symm p.2) := congrArg Complexify.lift (R.apply_symm_apply p.2).symm
  filter_upwards [hb.eventually he] with u hu
  rw [hi,G.axisFree_joint]
  exact congrArg im hu

end Hilbert16.Insertion.StateGraph


