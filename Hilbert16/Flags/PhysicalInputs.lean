module

public import Hilbert16.Flags.PhysicalRegular

@[expose] public section

/-! Checking a state graph's velocities component by component. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}

omit [IsScalarTower ℝ ℂ Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y] in
lemma pointAt_eq : G.pointAt ξ τ = fun w => (fun j => (G.W.Z j.rev w : ℂ), ξ (τ w)) := rfl

lemma velocity_of_components
    (hz : ∀ᶠ x in B.nearby, ∀ i, AnalyticAt ℝ (G.W.Z i) x)
    (hd : ∀ i v, Scales.diff (G.W.Z i) v ∈ G.physical ξ bg τ)
    (ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x)
    (hm : ∀ v (p : Y →L[ℂ] ℂ), G.Physical ξ bg τ (fun x => p (fderiv ℝ (ξ ∘ τ) x v))) :
    G.Velocity ξ bg τ := by
  constructor
  · rw [pointAt_eq]
    filter_upwards [hz,ha] with x hz ha
    exact (AnalyticAt.pi fun j : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (hz j.rev)).prod ha
  intro v p
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Physical ξ bg τ (f j) :=
    Physical.mul (hd j.rev v) (Physical.const _ _ _ _ _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Physical.sum Finset.univ fun i _ => hf i).add (hm v P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl

variable [CompleteSpace Y]

theorem calculus_of_linear (q : B.Y →L[ℝ] Y) (h : G.Probe q bg Prod.snd)
    (a : G.PreparedMap q bg Prod.snd Prod.snd B.b) (hd : G.W.Differential) :
    G.Calculus q bg Prod.snd := by
  refine ⟨h,velocity_of_components (eventually_all.mpr fun i => (hd i).analytic)
    (fun i v => a.regular h ((hd i).regular v)) ?_ ?_,a⟩
  · exact .of_forall fun _ => (q.analyticAt _).comp analyticAt_snd
  intro v p
  let L := q.comp (ContinuousLinearMap.snd ℝ B.X B.Y)
  change G.Physical q bg Prod.snd (fun x => p (fderiv ℝ L x v))
  simp only [ContinuousLinearMap.fderiv]
  exact Physical.const _ _ _ _ _

end Hilbert16.Insertion.StateGraph


