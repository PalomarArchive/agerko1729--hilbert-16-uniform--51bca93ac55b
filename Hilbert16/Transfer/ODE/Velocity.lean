module

public import Hilbert16.Transfer.ODE.Volterra

@[expose] public section

/-! Analyticity in both parameter and state for the
nonautonomous term evaluated along an arc. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

abbrev State (P : Type*) := P × ℂ × ℂ

private def embedding : P × Arc →L[ℂ] C(Time,State P) :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun t => (u.1,0,u.2 t),continuous_const.prodMk (continuous_const.prodMk u.2.continuous)⟩
    map_add' := fun _ _ => ContinuousMap.ext fun t => by simp
    map_smul' := fun _ _ => ContinuousMap.ext fun t => by simp
  } 1 (by
    intro u
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    change ‖(u.1,(0:ℂ),u.2 t)‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact max_le_max_left _ (u.2.norm_coe_le_norm t))

def trace (u : P × Arc) : C(Time,State P) :=
  ⟨fun t => (u.1,clock t,u.2 t),continuous_const.prodMk (clock.continuous.prodMk u.2.continuous)⟩

lemma trace_analytic (u : P × Arc) : AnalyticAt ℂ trace u := by
  have he : trace (P := P) = fun p => embedding p + trace 0 := by
    funext u
    refine ContinuousMap.ext fun t => ?_
    change (u.1,clock t,u.2 t) = (u.1+0,0+clock t,u.2 t+0)
    simp
  rw [he]
  exact ((embedding (P := P)).analyticAt u).add analyticAt_const

def velocity (g : State P → ℂ) (u : P × Arc) : Arc := substitute g (trace u)

variable {g : State P → ℂ} {u : Arc} {p : P}

lemma velocity_eq (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) (t : Time) :
    velocity g (p,u) t = g (p,clock t,u t) :=
  substitute_apply (fun t => (hg t).continuousAt) _

lemma velocity_hol (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) : AnalyticAt ℂ (velocity g) (p,u) :=
  (substitution (u := trace (p,u)) hg).1.comp (trace_analytic _)

def step (g : State P → ℂ) (q a : P → ℂ) (w : P × Arc) :=
  a w.1 • wave (-q w.1) + volterra (q w.1) (velocity g w)

set_option maxHeartbeats 800000 in
lemma step_analytic {q a : P → ℂ} (hq : AnalyticAt ℂ q p) (ha : AnalyticAt ℂ a p)
    (hg : ∀ t, AnalyticAt ℂ g (p,clock t,u t)) : AnalyticAt ℂ (step g q a) (p,u) := by
  have h : AnalyticAt ℂ (fun w : P × Arc => q w.1) (p,u) := hq.comp_of_eq analyticAt_fst rfl
  have e : AnalyticAt ℂ (fun w : P × Arc => a w.1) (p,u) := ha.comp_of_eq analyticAt_fst rfl
  have hw : AnalyticAt ℂ (fun w : P × Arc => wave (-q w.1)) (p,u) := (wave_hol _).comp h.neg
  have hh : AnalyticAt ℂ (fun w : P × Arc => volterra (q w.1) (velocity g w)) (p,u) := 
    (volterra_analytic _).comp (h.prod (velocity_hol hg))
  exact (e.smul hw).add hh

end Hilbert16.Transfer.ODE

