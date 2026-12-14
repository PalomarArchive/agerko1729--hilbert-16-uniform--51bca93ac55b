module

public import Hilbert16.Insertion.WalkProject

@[expose] public section

/-! Equations on the independent inputs. The derivative in
the eliminated directions has a right inverse with recorded
denominators. It does not change any surviving coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)

structure Surface where
  E : Type
  [grp : NormedAddCommGroup E]
  [sp : NormedSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ v.W.Ord = Module.finrank ℝ X.box.Y + Module.finrank ℝ E
  F : v.W.Inputs → E
  raw : ∀ a : E →L[ℝ] ℝ, a ∘ F ∈ v.W.ring S
  core : Core (v.W.ranges v.c) F
  zero : F ∘ v.p =ᶠ[X.box.nearby] 0
  J : X.points → E →L[ℝ] v.W.Ord
  tangent : ∀ᶠ z in X.box.ranges, ∀ e, v.recover (J z e) = 0 ∧ fderiv ℝ F (v.p z) (0,J z e) = e
  cleared : ∀ (a : v.W.Ord →L[ℝ] ℝ) e, Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (J z e))

attribute [instance] Surface.grp Surface.sp Surface.fin

def ordinaryD (z : X.points) : X.points →L[ℝ] v.W.Ord :=
  (ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ v.p z)

theorem tangent : ∀ᶠ z in X.box.ranges, ∀ u : X.points,
    (fderiv ℝ v.p z u).1 = X.graph.free u.1 ∧ v.recover (v.ordinaryD z u) = u.2 := by
  let a := ContinuousLinearMap.fst ℝ (Insertion.X X.system.f) v.W.Ord
  let b := v.recover.comp (ContinuousLinearMap.snd ℝ (Insertion.X X.system.f) v.W.Ord)
  let d := X.graph.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ X.box.X X.box.Y)
  have hr : (fun z => b (v.p z) + v.offset) = Prod.snd := funext v.restored
  have ho : a ∘ v.p =ᶠ[X.box.nearby] d := v.agree.fun_comp Prod.fst
  filter_upwards [eventually_bind.mp ho,v.trace.analytic.filter_mono X.box.ranges_le_nearby] with z hz hp u
  have ha := (a.hasFDerivAt.comp z hp.differentiableAt.hasFDerivAt).fderiv
  rw [EventuallyEq.fderiv_eq hz,d.fderiv] at ha
  have hb := ((b.hasFDerivAt.comp z hp.differentiableAt.hasFDerivAt).add_const v.offset).fderiv
  change fderiv ℝ (fun z => b (v.p z) + v.offset) z = _ at hb
  rw [hr,fderiv_snd] at hb
  exact ⟨congrArg (fun q : X.points →L[ℝ] _ => q u) ha.symm,congrArg (fun q : X.points →L[ℝ] _ => q u) hb.symm⟩

theorem ordinary_cleared (a : v.W.Ord →L[ℝ] ℝ) (u : X.points) :
    Cleared (D := X.chart) (v.W.ring S) L v.p (fun z => a (v.ordinaryD z u)) :=
  v.trace.coordinates (a.comp (ContinuousLinearMap.snd ℝ _ _)) u

variable {v} (s : v.Surface)

theorem Surface.flat : ∀ᶠ z in X.box.ranges, ∀ u, fderiv ℝ s.F (v.p z) (fderiv ℝ v.p z u) = 0 := by
  filter_upwards [eventually_bind.mp s.zero,v.trace.analytic.filter_mono X.box.ranges_le_nearby,
    v.goes.eventually s.core.analytic] with z he ha hb u
  have ht := fderiv_comp z hb.differentiableAt ha.differentiableAt
  rw [EventuallyEq.fderiv_eq he,fderiv_zero] at ht
  exact congrArg (fun q : X.points →L[ℝ] _ => q u) ht.symm

def Surface.start (B : Vertex K) (S : B.fields) (L : HitFloor) : (View.start B S L).Surface where
  E := Fin 0 → ℝ
  dim := by
    change Module.finrank ℝ (B.box.Y × (Fin 0 → ℝ) × (Fin 0 → ℝ)) = _
    simp
  F := fun _ => 0
  raw a := RawTerm.const (a 0)
  core := Core.const 0
  zero := .rfl
  J _ := 0
  tangent := Eventually.of_forall fun _ e => ⟨map_zero _,Subsingleton.elim _ e⟩
  cleared a _ := Cleared.from_base (R := (Workspace.start B).ring S) (D := B.chart) (L := L)
    (p := View.includeStart B) (RawTerm.const (a 0))

end View
end Hilbert16.Insertion
