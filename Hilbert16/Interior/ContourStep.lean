module

public import Hilbert16.Interior.ContourCost

@[expose] public section

/-! # Integrably bounded forcing and damping in a segment -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Transfer.ODE
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

structure Force (g : State P → ℂ) (p : P) (R B : ℝ) (m : ℝ → ℝ) : Prop where
  cost : Cost m B
  positive : ∀ t : Time, 0 ≤ m t
  hol : ∀ t : Time, ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ g (p,Transfer.ODE.clock t,z)
  size : ∀ t : Time, ∀ z, ‖z‖ ≤ R → ‖g (p,Transfer.ODE.clock t,z)‖ ≤ m t
  slope : ∀ t : Time, ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
    ‖g (p,Transfer.ODE.clock t,z)-g (p,Transfer.ODE.clock t,w)‖ ≤ m t*‖z-w‖

structure Control (g : State P → ℂ) (q a : P → ℂ) (R B : ℝ) (p : P) : Prop where
  damp : AnalyticAt ℂ q p
  input : AnalyticAt ℂ a p
  sign : 0 ≤ (q p).re
  gap : ‖a p‖+B < R
  small : B ≤ 1/2
  force : ∃ m,Force g p R B m

namespace Control
variable {g : State P → ℂ} {q a : P → ℂ} {R B : ℝ} {p : P} {u v : Arc}
  (h : Control g q a R B p)
include h

theorem pos : 0 < R := (add_nonneg (norm_nonneg _) h.force.choose_spec.cost.pos).trans_lt h.gap

theorem trace_hol (hu : ‖u‖ ≤ R) (t : Time) : AnalyticAt ℂ g (p,Transfer.ODE.clock t,u t) :=
  h.force.choose_spec.hol _ _ ((u.norm_coe_le_norm _).trans hu)

theorem at_step (hu : ‖u‖ ≤ R) : ‖step g q a (p,u)‖ ≤ ‖a p‖+B := by
  obtain ⟨m,hm⟩ := h.force
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (wave_le h.sign)
  refine hm.cost.volterra h.sign fun t => ?_
  rw [velocity_eq (h.trace_hol hu)]
  exact hm.size _ _ ((u.norm_coe_le_norm _).trans hu)

theorem bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    dist (step g q a (p,u)) (step g q a (p,v)) ≤ dist u v/2 := by
  obtain ⟨m,hm⟩ := h.force
  simp only [step,dist_eq_norm,add_sub_add_left_eq_sub,← volterra_sub]
  refine ((hm.cost.scale (norm_nonneg (u-v))).volterra h.sign ?_).trans ?_
  · intro t
    rw [ContinuousMap.sub_apply,velocity_eq (h.trace_hol hu),velocity_eq (h.trace_hol hv),mul_comm]
    exact (hm.slope _ _ _ ((u.norm_coe_le_norm _).trans hu) ((v.norm_coe_le_norm _).trans hv)).trans
      (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) (hm.positive t))
  linarith [mul_le_mul_of_nonneg_left h.small (norm_nonneg (u-v))]

theorem unique (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hu' : step g q a (p,u) = u) (hv' : step g q a (p,v) = v) : u = v := by
  have he := h.bound hu hv
  rw [hu',hv'] at he
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x:=u) (y:=v)])

end Control

def select (g : State P → ℂ) (q a : P → ℂ) (R : ℝ) (p : P) : Arc :=
  Classical.epsilon (fun u => ‖u‖ ≤ R ∧ step g q a (p,u) = u)

theorem Control.select_eq {g : State P → ℂ} {q a : P → ℂ} {R B : ℝ} {p : P} {u : Arc}
    (h : Control g q a R B p) (hu : ‖u‖ ≤ R) (he : step g q a (p,u) = u) :
    select g q a R p = u := by
  have hw : ‖select g q a R p‖ ≤ R ∧ step g q a (p,select g q a R p) = select g q a R p :=
    Classical.epsilon_spec (show ∃ w, ‖w‖ ≤ R ∧ step g q a (p,w) = w from ⟨u,hu,he⟩)
  exact h.unique hw.1 hu hw.2 he

theorem analytic_select [CompleteSpace P] {g : State P → ℂ} {q a : P → ℂ} {R B : ℝ} {p : P}
    (h : ∀ᶠ y in 𝓝 p, Control g q a R B y) :
    AnalyticAt ℂ (select g q a R) p ∧ ‖select g q a R p‖ ≤ ‖a p‖+B ∧
      step g q a (p,select g q a R p) = select g q a R p := by
  obtain ⟨U,hU,ho,hp⟩ := _root_.mem_nhds_iff.mp h
  have hc : Contraction (step g q a) U R := by
    refine ⟨ho,(hU hp).pos,?_,fun _ h _ hu => ((hU h).at_step hu).trans_lt (hU h).gap,
      fun _ h _ _ hu hv => (hU h).bound hu hv⟩
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    exact step_analytic (hU ht).damp (hU ht).input ((hU ht).trace_hol (mem_closedBall_zero_iff.mp hu))
  obtain ⟨f,hf,hh⟩ := hc.analytic_solution
  have he x (hx : x ∈ U) := (hU hx).select_eq (hh _ hx).1.le (hh _ hx).2
  refine ⟨(hf _ hp).congr ((ho.eventually_mem hp).mono fun x hx => (he _ hx).symm),?_⟩
  rw [he _ hp]
  exact ⟨(hh _ hp).2 ▸ (hU hp).at_step (hh _ hp).1.le,(hh _ hp).2⟩

end Hilbert16.Interior.Contour

