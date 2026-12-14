module

public import Hilbert16.Assembly.System

@[expose] public section

/-! # Independence of the cut coordinates and the graph equations -/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Holonomy
open scoped Topology

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {k : ℕ} {p : P} {V : Plane → Plane} {C : Set Plane} {x : Vars k Z}
  {L : I k → Rule P Z}

def endpoint (i : I k) : Vars k Z →L[ℝ] Plane :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

abbrev Boxes (V : Plane → Plane) (x : Vars k Z) := ∀ i, Box V (x.1 i)

def transverse (B : Boxes V x) (y : Vars k Z) (i : I k) := (B i).ξ (y.1 i)

theorem analytic_transverse (B : Boxes V x) : AnalyticAt ℝ (transverse B) x :=
  analyticAt_pi_iff.mpr fun i => (B i).analyticξ.comp_of_eq ((endpoint i).analyticAt x) rfl

theorem derivative_transverse (B : Boxes V x) (u : Vars k Z) (i : I k) :
    fderiv ℝ (transverse B) x u i = fderiv ℝ (B i).ξ (x.1 i) (u.1 i) := by
  let e := endpoint (Z := Z) i
  let f : Cyclic.Rows k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h₁ := f.hasFDerivAt.comp x (analytic_transverse B).differentiableAt.hasFDerivAt
  have h : DifferentiableAt ℝ (B i).ξ (e x) := (B i).analyticξ.differentiableAt
  have h₂ := h.hasFDerivAt.comp x e.hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) u

def graph (L : I k → Rule P Z) (p : P) (x : Vars k Z) := ((system L).eqn p x).1

theorem analytic_graph (h : target L p V C x) : AnalyticAt ℝ (graph L p) x :=
  analyticAt_fst.comp ((system L).analytic_eqn p x (target_mem L h).1)

theorem derivative_graph (h : target L p V C x) (u : I k → Z) (i : I k) :
    fderiv ℝ (graph L p) x (0,u) i =
      fderiv ℝ (fun a => ((L i).eqn p ((port i x).1,a)).1) (x.2 i) (u i) := by
  let g := fun a => ((L i).eqn p ((port i x).1,a)).1
  let pr : (I k → Z) →L[ℝ] Z := ContinuousLinearMap.proj i
  obtain ⟨H⟩ := h.2 i
  have hg : AnalyticAt ℝ g (x.2 i) :=
    (analyticAt_fst.comp ((L i).analytic_eqn p _ H.inside)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hh := pr.hasFDerivAt.comp x (analytic_graph h).differentiableAt.hasFDerivAt
  have h₁ := hh.comp (f := fun z => (x.1,z)) x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  have h' : DifferentiableAt ℝ g (pr x.2) := hg.differentiableAt
  have h₂ := h'.hasFDerivAt.comp x.2 pr.hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) u

def flatten (k : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    (I k → Z) ≃L[ℝ] (Fin (Module.finrank ℝ (I k → Z)) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

theorem independent [FiniteDimensional ℝ Z] (h : target L p V C x) (B : Boxes V x) :
    Surjective ((fderiv ℝ (flatten k Z ∘ graph L p) x).prod (fderiv ℝ (transverse B) x)) := by
  have hg : Surjective (fun u => fderiv ℝ (graph L p) x (0,u)) := by
    intro v
    choose u hu using fun i => (Classical.choice (h.2 i)).regular (v i)
    exact ⟨u,funext fun i => (derivative_graph h u i).trans (hu i)⟩
  have hr : Surjective (fderiv ℝ (transverse B) x) := by
    intro v
    let w : Vars k Z := (fun i => v i • Rotation.J (V (x.1 i)),0)
    refine ⟨w,funext fun i => ?_⟩
    rw [derivative_transverse]
    simp [w,(B i).derivative]
  let e := flatten k Z
  let a := (ContinuousLinearMap.inr ℝ (I k → Plane) (I k → Z)).comp e.symm.toContinuousLinearMap
  apply Cyclic.regular_block a _ hr
  · apply ContinuousLinearMap.ext
    intro w
    funext i
    change fderiv ℝ (transverse B) x (0,e.symm w) i = 0
    rw [derivative_transverse]
    exact map_zero _
  intro v
  obtain ⟨u,hu⟩ := hg (e.symm v)
  refine ⟨e u,?_⟩
  rw [((flatten k Z).hasFDerivAt.comp x (analytic_graph h).differentiableAt.hasFDerivAt).fderiv]
  change e (fderiv ℝ (graph L p) x (0,e.symm (e u))) = v
  dsimp only at hu
  rw [e.symm_apply_apply,hu,e.apply_symm_apply]

end
end Hilbert16.Assembly
