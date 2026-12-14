module

public import Hilbert16.Transfer.ODE.Weight

@[expose] public section

/-! Weighted contraction and residual estimates for an undamped equation. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

lemma primitive_bound (u : Arc) : ‖primitive u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
    (fun s _ => u.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

@[simp] lemma wave_zero : wave 0 = 1 := by ext t; simp [wave_apply]

def operator (g : State P → ℂ) (a : P → ℂ) := step g 0 a

omit [NormedSpace ℂ P] in
lemma operator_eq (g : State P → ℂ) (a : P → ℂ) (x : P × Arc) :
    operator g a x = a x.1 • 1 + primitive (velocity g x) := by simp [operator,step,volterra]

structure Undamped (g : State P → ℂ) (a : P → ℂ) (R : ℝ) (W : Weight) (p : P) : Prop where
  initial : AnalyticAt ℂ a p
  hol : ∀ t : Time, ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ g (p,clock t,z)
  lip : ∀ t : Time, ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R →
    ‖g (p,clock t,z)-g (p,clock t,w)‖ ≤ W.cost t*‖z-w‖

def select (g : State P → ℂ) (a : P → ℂ) (R : ℝ) (p : P) : Arc := by
  classical
  exact if h : ∃ u : Arc, ‖u‖ ≤ R ∧ operator g a (p,u) = u then h.choose else 0

namespace Undamped
variable {g : State P → ℂ} {a : P → ℂ} {R : ℝ} {W : Weight} {p : P} {u v : Arc}
variable (H : Undamped g a R W p)
include H

lemma trace (hu : ‖u‖ ≤ R) (t : Time) : AnalyticAt ℂ g (p,clock t,u t) :=
  H.hol t _ ((u.norm_coe_le_norm t).trans hu)

lemma analytic (hu : ‖u‖ ≤ R) : AnalyticAt ℂ (operator g a) (p,u) :=
  step_analytic analyticAt_const H.initial (H.trace hu)

lemma bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖W.down (operator g a (p,u)-operator g a (p,v))‖ ≤ ‖W.down (u-v)‖/2 := by
  rw [operator_eq,operator_eq,add_sub_add_left_eq_sub,← map_sub]
  refine W.half fun t => ?_
  simp only [ContinuousMap.sub_apply,velocity_eq (H.trace hu),velocity_eq (H.trace hv)]
  exact H.lip _ _ _ ((u.norm_coe_le_norm _).trans hu) ((v.norm_coe_le_norm _).trans hv)

theorem compare (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) (hv : ‖v‖ ≤ R) :
    ‖u-v‖ ≤ 2*W.max*‖operator g a (p,v)-v‖ := by
  have hk := H.bound hu hv
  rw [he,W.down_sub,W.down_sub] at hk
  have ht := norm_sub_le_norm_sub_add_norm_sub (W.down u) (W.down (operator g a (p,v))) (W.down v)
  have hs : ‖W.down (u-v)‖ ≤ 2*‖operator g a (p,v)-v‖ := by
    have hi := W.down_bound (operator g a (p,v)-v)
    rw [W.down_sub] at hi ⊢
    linarith
  have hh := W.up_bound (W.down (u-v))
  rw [W.up_down] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hs W.max_pos.le)).trans_eq (by ring)

theorem select_eq (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) : select g a R p = u := by
  have hh : ∃ v : Arc, ‖v‖ ≤ R ∧ operator g a (p,v) = v := ⟨u,hu,he⟩
  rw [select,dite_eq_left hh]
  simpa [he,sub_eq_zero] using H.compare hh.choose_spec.1 hh.choose_spec.2 hu

lemma arc {f : ℝ → ℂ} {r : Arc} {S : ℝ} (h₀ : f 0 = a p) (hb : ∀ t : Time, ‖f t‖ ≤ S)
    (hS : S ≤ R) (hd : ∀ t : Time, HasDerivAt f (g (p,clock t,f t)+r t) (t:ℝ)) :
    ∃ v : Arc, ‖v‖ ≤ S ∧ ‖operator g a (p,v)-v‖ ≤ ‖r‖ ∧ ∀ t : Time, v t = f t := by
  let v : Arc := ⟨fun t => f t,continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hv : ‖v‖ ≤ S := (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hb left))).mpr hb
  let w := velocity g (p,v)
  have hh (t : Time) : HasDerivAt f (-(0:ℂ)*f t+(w+r) t) (t:ℝ) := by
    rw [ContinuousMap.add_apply,neg_zero,zero_mul,zero_add,show w t = g (p,clock t,f t) from
      velocity_eq (H.trace (hv.trans hS)) t]
    exact hd t
  have hx : v = operator g a (p,v) + primitive r := by
    have ht : v = a p • wave (-(0:ℂ)) + volterra 0 (w+r) :=
      ContinuousMap.ext fun t => (evolve_unique h₀ hh t).trans (evolve_eq _ _ _ t)
    simpa [operator_eq,volterra,w,add_assoc] using ht
  refine ⟨v,hv,?_,fun _ => rfl⟩
  rw [norm_sub_rev,show v-operator g a (p,v) = primitive r from sub_eq_iff_eq_add'.mpr hx]
  exact primitive_bound r

lemma actual (hu : ‖u‖ ≤ R) (he : operator g a (p,u) = u) :
    ∃ f : ℝ → ℂ, f 0 = a p ∧ ∀ t : Time, f t = u t ∧ HasDerivAt f (g (p,clock t,f t)) (t:ℝ) := by
  let f := evolve 0 (a p) (velocity g (p,u))
  have ht (t : Time) : f t = u t := (evolve_eq _ _ _ t).trans (DFunLike.congr_fun he t)
  refine ⟨f,evolve_zero _ _ _,fun t => ⟨ht t,?_⟩⟩
  simpa [velocity_eq (H.trace hu),← ht t] using evolve_deriv 0 (a p) (velocity g (p,u)) t

end Undamped
end Hilbert16.Transfer.ODE

