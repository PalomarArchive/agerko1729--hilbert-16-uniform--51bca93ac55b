module

public import Hilbert16.Flags.Physical

@[expose] public section

/-! Directional derivatives of transfer readings on the full independent chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)

structure Velocity : Prop where
  analytic : ∀ᶠ x in B.nearby, AnalyticAt ℝ (G.pointAt ξ τ) x
  mem : ∀ (v : B.X × B.Y) (p : Point D.n Y →L[ℂ] ℂ),
    G.Physical ξ bg τ (fun x => p (fderiv ℝ (G.pointAt ξ τ) x v))

def slope (f : B.X × B.Y → ℂ) (v : B.X × B.Y) (x : B.X × B.Y) := fderiv ℝ f x v

variable {G ξ bg τ} [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  (h : G.Probe ξ bg τ) (a : G.Velocity ξ bg τ)
  {F : Point D.n Y → ℂ} {g : Y → ℂ} {f : B.X × B.Y → ℂ}

include h a

theorem Velocity.analytic_input (hf : D.M.StrongValue bg (ξ B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt ξ τ) x := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  filter_upwards [a.analytic,h.ambient.eventually hf.analytic] with x hx hu
  exact hu.restrictScalars.comp hx

theorem Velocity.diff_input (hf : D.M.StrongValue bg (ξ B.b) F g) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope (F ∘ G.pointAt ξ τ) v) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let t := G.pointAt ξ τ
  let b := Module.finBasis ℂ (Point D.n Y)
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Physical ξ bg τ (Q i) :=
    (a.mem v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Physical.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [a.analytic,h.ambient.eventually hf.analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]

omit h [FiniteDimensional ℂ Y] in
lemma Velocity.analytic_power (e : Exponent (D.n+1)) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (Complex.ofReal ∘ G.W.monomial e) x := by
  have he : Complex.ofReal ∘ G.W.monomial e = powerFn e ∘ G.pointAt ξ τ :=
    funext fun w => (G.point_character ξ τ e w).symm
  rw [he]
  exact a.analytic.mono fun _ hx => (analytic_powerFn _ e).restrictScalars.comp hx

omit h [FiniteDimensional ℂ Y] in
lemma Velocity.diff_power (e : Exponent (D.n+1)) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope (Complex.ofReal ∘ G.W.monomial e) v) := by
  let Q := -(∑ i, (ofLex e i : ℂ) • ((ContinuousLinearMap.proj (down le_rfl i)).comp
    (ContinuousLinearMap.fst ℂ (Fin (D.n+1) → ℂ) Y)))
  have he : Complex.ofReal ∘ G.W.monomial e = (fun x => Complex.exp (Q (G.pointAt ξ τ x))) := by
    funext x
    rw [comp_apply,← G.point_character ξ τ]
    change Complex.exp (-∑ i, (ofLex e i : ℂ) * (G.pointAt ξ τ x).1 (down le_rfl i)) = _
    simp [Q]
  refine ((Physical.power e).mul (a.mem v Q)).congr ?_
  filter_upwards [a.analytic] with x hx
  have hd := (((Q.restrictScalars ℝ).hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).cexp).fderiv
  rw [he,Pi.mul_apply,slope]
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℂ => d v) hd.symm

end Hilbert16.Insertion.StateGraph

