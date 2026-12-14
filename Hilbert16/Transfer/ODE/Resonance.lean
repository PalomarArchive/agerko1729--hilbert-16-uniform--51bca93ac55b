module

public import Hilbert16.Transfer.ODE.Rotation
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Projection onto the linear resonance, and bounds for
the inverse in the supremum norm. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

lemma integral_const (z : ℂ) : integral (ContinuousMap.const Time z) = z := by
  change (∫ _ in (0:ℝ)..1, z) = _
  simp

lemma integral_ramp : integral ramp = 0 := by
  let f := fun t : ℝ => ((t:ℂ)^2-(t:ℂ))/2
  have h (t : Time) : HasDerivAt f (ramp t) (t:ℝ) := by
    refine ((((ofReal_deriv t).pow 2).sub (ofReal_deriv t)).div_const 2).congr_deriv ?_
    change _ = (↑(t:ℝ):ℂ)-1/2
    ring
  simpa [f] using integral_FTC h

lemma norm_ramp (t : Time) : ‖ramp t‖ ≤ 1 := by
  change ‖(↑(t:ℝ):ℂ)-1/2‖ ≤ _
  rw [show (1/2:ℂ) = ↑(1/2:ℝ) by push_cast; rfl,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩

lemma norm_turn : ‖turn‖ ≤ 8 := by
  simp [turn,abs_of_pos Real.pi_pos]
  linarith [Real.pi_lt_four]

variable {f : P × ℂ → ℂ} {p : P} {z : ℂ} {R M : ℝ}

theorem invert_bound (h : ∀ t : Time, AnalyticAt ℂ f (p,z*circle t))
    (hb : ∀ t : Time, ‖f (p,z*circle t)‖ ≤ M) : ‖invert f (p,z)‖ ≤ 8*M := by
  rw [invert,norm_mul]
  refine mul_le_mul norm_turn (mean_bound h fun t => ?_) (norm_nonneg _) (by norm_num)
  rw [ContinuousMap.mul_apply,norm_mul,norm_mul,reverse_norm,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ramp t)).trans (hb t)

lemma slopes_zero (ha : AnalyticAt ℂ f (p,0)) :
    slope (resonance f) (p,0) = slope f (p,0) ∧ slope (invert f) (p,0) = 0 := by
  have h (t : Time) : AnalyticAt ℂ f (p,0*circle t) := by rwa [zero_mul]
  have hv : rotatedDeriv f p 0 = ContinuousMap.const Time (slope f (p,0)) := by
    refine ContinuousMap.ext fun t => ?_
    simp only [rotatedDeriv,ContinuousMap.mul_apply,pull_eq (fun t => slope_hol (h t)),zero_mul,
      ← mul_assoc,reverse_circle,one_mul,ContinuousMap.const_apply]
  constructor
  · have hd := (slope_deriv (mean_hol (b := reverse) h)).unique (mean_deriv h)
    change _ = integral (rotatedDeriv f p 0) at hd
    rw [hv,integral_const] at hd
    exact hd
  rw [invert_deriv h,hv,show ramp * ContinuousMap.const Time (slope f (p,0)) = (slope f (p,0)) • ramp by
    ext t; exact mul_comm _ _,map_smul,integral_ramp,smul_zero,mul_zero]

private lemma euler_linear (hz : z ∈ ball 0 R) (ha : ∀ x ∈ ball 0 R, AnalyticAt ℂ f (p,x))
    (he : ∀ x ∈ ball 0 R, x * slope f (p,x) = f (p,x)) : f (p,z) = z*slope f (p,0) := by
  let S := ball (0:ℂ) R
  let g := fun t => slope f (p,t)
  let v := fun t => slope (slope f) (p,t)
  have hd (t) (ht : t ∈ S) : HasDerivAt g (v t) t := slope_deriv (slope_hol (ha _ ht))
  have hu (t) (ht : t ∈ S) (hn : t ≠ 0) : v t = 0 := by
    have h : (fun x => f (p,x)) =ᶠ[𝓝 t] fun x => x*g x :=
      (isOpen_ball.eventually_mem ht).mono fun _ h => (he _ h).symm
    have hh := (slope_deriv (ha _ ht)).unique (((hasDerivAt_id' t).mul (hd _ ht)).congr_of_eventuallyEq h)
    have hh' : t*v t = 0 := by change g t = 1*g t + t*v t at hh; linear_combination -hh
    exact (mul_eq_zero.mp hh').resolve_left hn
  have hw (t) (ht : t ∈ S) : v t = 0 := by
    rcases ne_or_eq t 0 with hn | rfl
    · exact hu _ ht hn
    have h' : v =ᶠ[𝓝[≠] (0:ℂ)] 0 := by
      filter_upwards [(isOpen_ball.eventually_mem ht).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with x h hx using hu x h hx
    have hv : ContinuousAt v 0 := (slope_deriv (slope_hol (slope_hol (ha _ ht)))).continuousAt
    exact tendsto_nhds_unique (hv.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' h'.symm)
  have h₀ : (0:ℂ) ∈ S := mem_ball_self ((dist_nonneg).trans_lt hz)
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun t ht => ((hd t ht).deriv).trans (hw _ ht)) hz h₀
  exact (he _ hz).symm.trans (congrArg (z * ·) hh)

theorem invert_equation (hz : ‖z‖ < R) (ha : ∀ w, ‖w‖ < R → AnalyticAt ℂ f (p,w)) :
    z*slope (invert f) (p,z) - invert f (p,z) = f (p,z) - z*slope f (p,0) := by
  have hc (w : ℂ) (hw : w ∈ ball 0 R) (t : Time) : AnalyticAt ℂ f (p,w*circle t) :=
    ha _ (by simpa using mem_ball_zero_iff.mp hw)
  have hz' := mem_ball_zero_iff.mpr hz
  have he := euler_linear (f := resonance f) hz' (fun _ h => mean_hol (hc _ h)) (fun _ h => resonance_euler (hc _ h))
  have h₀ := slopes_zero (ha 0 (by simpa using (norm_nonneg _).trans_lt hz))
  rw [invert_euler (hc _ hz'),he,h₀.1]

end Hilbert16.Transfer.ODE

