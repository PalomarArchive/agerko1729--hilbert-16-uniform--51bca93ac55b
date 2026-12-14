module

public import Hilbert16.Interior.ContourStep

@[expose] public section

/-! # Exact solutions of the damped complex equation on a unit segment -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Transfer.ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {g : State P → ℂ} {q a : P → ℂ} {R B : ℝ} {p : P}

def finish (g : State P → ℂ) (q a : P → ℂ) (R : ℝ) (p : P) :=
  select g q a R p right

structure Solved (g : State P → ℂ) (q a : P → ℂ) (R : ℝ) (p : P) (u : ℝ → ℂ) : Prop where
  start : u 0 = a p
  room : ∀ t : Time, ‖u t‖ ≤ R
  equation : ∀ t : Time, HasDerivAt u (-q p * u t + g (p,Transfer.ODE.clock t,u t)) (t:ℝ)

theorem Control.identify (h : Control g q a R B p) {u : ℝ → ℂ} (hs : Solved g q a R p u) :
    ∀ t : Time, select g q a R p t = u t := by
  let x : Arc := ⟨fun t => u t,continuous_iff_continuousAt.mpr fun t =>
    (hs.equation t).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hx : ‖x‖ ≤ R := (ContinuousMap.norm_le _ h.pos.le).mpr hs.room
  have he (t : Time) : HasDerivAt u (-q p*u t + velocity g (p,x) t) (t:ℝ) := by
    rw [velocity_eq (h.trace_hol hx)]
    exact hs.equation t
  have hh : step g q a (p,x) = x :=
    ContinuousMap.ext fun t => ((evolve_unique hs.start he t).trans (evolve_eq _ _ _ t)).symm
  intro t
  rw [h.select_eq hx hh]
  rfl

theorem Control.endpoint (h : Control g q a R B p) {u : ℝ → ℂ} (hs : Solved g q a R p u) :
    finish g q a R p = u 1 := h.identify hs right

theorem segment_transfer [CompleteSpace P] (h : ∀ᶠ y in 𝓝 p,Control g q a R B y) :
    AnalyticAt ℂ (finish g q a R) p ∧ ‖finish g q a R p‖ ≤ ‖a p‖+B ∧
      ∃ u,Solved g q a R p u ∧ u 1 = finish g q a R p := by
  obtain ⟨ha,hs,he⟩ := analytic_select h
  let x := select g q a R p
  have hx : ‖x‖ ≤ R := hs.trans h.self_of_nhds.gap.le
  let u := evolve (q p) (a p) (velocity g (p,x))
  have hu (t : Time) : u t = x t := (evolve_eq _ _ _ t).trans (DFunLike.congr_fun he t)
  refine ⟨((ContinuousMap.evalCLM ℂ (M:=ℂ) right).analyticAt _).comp ha,(x.norm_coe_le_norm right).trans hs,
    u,⟨evolve_zero _ _ _,fun t => ?_,fun t => ?_⟩,hu right⟩
  · rw [hu]; exact (x.norm_coe_le_norm _).trans hx
  have hd := evolve_deriv (q p) (a p) (velocity g (p,x)) t
  rw [velocity_eq (h.self_of_nhds.trace_hol hx),← hu t] at hd
  exact hd

end Hilbert16.Interior.Contour
