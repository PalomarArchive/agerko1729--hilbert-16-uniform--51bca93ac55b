module

public import Hilbert16.Interior.Envelope

@[expose] public section

/-! # Analytic endpoints for vanishing residuals with damping -/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

structure Residual (P Q : Type) (n : ℕ) where
  ordinary : P × Plane → Q
  fast : P × Plane → Amplitudes n
  factor : P × Plane → ℝ
  damping : P × Plane → ℝ

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {f : KernelArg Q n → ℝ} {K : Set Q}
  {ρ R : ℝ} {E : Profile n} (G : Envelope f K ρ R E)

theorem Envelope.controls {v : Amplitudes n} {L t : ℝ}
    (h : ∀ i, |v i| ≤ G.cap*layer (E.endAt i) (E.r i) L t) : ‖v‖ ≤ G.size L t := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).trans ?_
  have he := norm_le_pi_norm (E.val (fun _ => G.cap) L t) i
  simpa [Profile.val,Real.norm_eq_abs,abs_of_pos G.pos,abs_of_pos (layer_positive ..)] using he

namespace Residual

variable (A : Residual P Q n)

def field (f : KernelArg Q n → ℝ) (u : P × Plane) :=
  A.factor u * (f (A.ordinary u,A.fast u,u.2.2)-f (A.ordinary u,0,u.2.2)) - A.damping u*u.2.2

structure At (w : P) (L : ℝ) (u : Plane) : Prop where
  a : AnalyticAt ℝ A.ordinary (w,u)
  x : AnalyticAt ℝ A.fast (w,u)
  l : AnalyticAt ℝ A.factor (w,u)
  d : AnalyticAt ℝ A.damping (w,u)
  inside : A.ordinary (w,u) ∈ K
  bound : ‖A.fast (w,u)‖ ≤ G.size L u.1
  scale : |A.factor (w,u)| ≤ L
  damped : 0 ≤ A.damping (w,u)

variable {G A} {w : P} {L : ℝ} {u : Plane}

theorem At.analytic (h : At G A w L u) (hu : u ∈ Strip R) :
    AnalyticAt ℝ (A.field f) (w,u) := by
  have hL := (abs_nonneg _).trans h.scale
  have hx := h.bound.trans (G.size_bound hL hu.1)
  have h₁ := G.analytic (A.ordinary (w,u),A.fast (w,u),u.2)
    ⟨h.inside,mem_closedBall_zero_iff.mpr hx,hu.2⟩
  have h₂ := G.analytic (A.ordinary (w,u),0,u.2)
    ⟨h.inside,Metric.mem_closedBall_self (G.pos.le.trans G.small),hu.2⟩
  have hs : AnalyticAt ℝ (fun z : P × Plane => z.2.2) (w,u) := analyticAt_snd.comp analyticAt_snd
  exact (h.l.mul ((h₁.comp_of_eq (h.a.prod (h.x.prod hs)) rfl).sub
    (h₂.comp_of_eq (h.a.prod (analyticAt_const.prod hs)) rfl))).sub (h.d.mul hs)

theorem solve [CompleteSpace P] {v : ℝ} (hL : 0 ≤ L) (hv : |v| ≤ G.cap)
    (h : ∀ u ∈ Strip R, At G A w L u) :
    (w,v) ∈ valid (A.field f) ∧ (∀ t ∈ Time, |solution (A.field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint (A.field f)) (w,v) := by
  have hc : G.Covers L (fun u => A.field f (w,u)) := by
    intro t ht z hz
    have hh := h (t,z) ⟨ht,abs_le.mp hz⟩
    refine ⟨_,hh.inside,_,hh.bound,_,hh.damped,?_⟩
    dsimp only [field]
    rw [sub_add_cancel,abs_mul]
    exact mul_le_mul_of_nonneg_right hh.scale (abs_nonneg _)
  obtain ⟨ha,hb⟩ := G.solve hL hv (fun u hu => (h u hu).analytic hu) hc
  exact ⟨ha,hb,analytic_endpoint ha⟩

end Residual
end
end Hilbert16.Interior
