module

public import Hilbert16.Flags.PhysicalVelocity
public import Hilbert16.Flags.RegularField

@[expose] public section

/-! A probe with controlled input velocities differentiates the signed algebra at every order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
  (h : G.Probe ξ bg τ) (a : G.Velocity ξ bg τ)
  {f : B.X × B.Y → ℂ} {F : B.Scalar}
include h a

theorem Velocity.hol (hf : G.Physical ξ bg τ f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact a.analytic_input h hf
  | power e => exact a.analytic_power e
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt

theorem Velocity.slope_mem (hf : G.Physical ξ bg τ f) (v : B.X × B.Y) :
    G.Physical ξ bg τ (slope f v) := by
  induction hf with
  | input hf => exact a.diff_input h hf v
  | power e => exact a.diff_power e v
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [a.hol h hf,a.hol h hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [a.hol h hf,a.hol h hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht

theorem Velocity.hol_real (hf : F ∈ G.physical ξ bg τ) : ∀ᶠ x in B.nearby, AnalyticAt ℝ F x :=
  (a.hol h hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx

theorem Velocity.diff_mem (hf : F ∈ G.physical ξ bg τ) (v : B.X × B.Y) :
    Scales.diff F v ∈ G.physical ξ bg τ := by
  refine (a.slope_mem h hf v).congr ?_
  filter_upwards [a.hol_real h hf] with x hx
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℂ => d v) hd

theorem Velocity.jet (hf : F ∈ G.physical ξ bg τ) (k : ℕ) (v : B.Y) :
    Scales.jet F k v ∈ G.physical ξ bg τ := by
  induction k with
  | zero => exact physical_congr hf (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    refine physical_congr (a.diff_mem h ih (0,v)) ?_
    filter_upwards [a.hol_real h hf,a.hol_real h ih] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)

omit a in
lemma Probe.physical_asymptotic (hf : F ∈ G.physical ξ bg τ) : G.W.Asymptotic F := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  rcases h.physical_order hf with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he

theorem Velocity.differentiated (hf : F ∈ G.physical ξ bg τ)
    (ho : ∀ g : B.Y → ℝ, AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ G.physical ξ bg τ) :
    G.W.Differentiated F where
  analytic := (a.hol_real h hf).filter_mono B.ranges_le_nearby
  derivative _ hg k v := h.physical_asymptotic ((G.physical ξ bg τ).sub_mem (a.jet h hf k v)
    (ho _ (axial_analytic hg k v)))

end Hilbert16.Insertion.StateGraph

