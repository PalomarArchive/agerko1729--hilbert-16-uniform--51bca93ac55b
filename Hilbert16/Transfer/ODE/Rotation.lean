module

public import Hilbert16.Transfer.ODE.Line

@[expose] public section

/-! The inverse of the nonresonant part of z ∂z - 1
is a bounded integral operator on the same disc. The
periodic boundary term identifies the resonance. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def turn : ℂ := 2*Real.pi*Complex.I
def circle := wave turn
def reverse := wave (-turn)
def ramp := clock - ContinuousMap.const Time (1/2:ℂ)

lemma turn_ne : turn ≠ 0 := by simp [turn,Real.pi_ne_zero]

@[simp] lemma circle_norm (t : Time) : ‖circle t‖ = 1 := by
  simp [circle,norm_wave,turn,Complex.mul_re,Complex.mul_im]

@[simp] lemma reverse_norm (t : Time) : ‖reverse t‖ = 1 := by
  simp [reverse,norm_wave,turn,Complex.mul_re,Complex.mul_im]

@[simp] lemma reverse_circle (t : Time) : reverse t * circle t = 1 := by
  rw [reverse,circle,wave_apply,wave_apply]
  exact signal_cancel _ _

def resonance (f : P × ℂ → ℂ) := mean circle reverse f
def invert (f : P × ℂ → ℂ) (w : P × ℂ) := turn * mean circle (ramp*reverse) f w

def orbit (f : P × ℂ → ℂ) (p : P) (z : ℂ) (t : ℝ) := signal (-turn) t * f (p,z*signal turn t)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma orbit_zero (f : P × ℂ → ℂ) (p z) : orbit f p z 0 = f (p,z) := by simp [orbit]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma orbit_one (f : P × ℂ → ℂ) (p z) : orbit f p z 1 = f (p,z) := by
  simp [orbit,signal,turn,Complex.exp_neg,Complex.exp_two_pi_mul_I]

def rotated (f : P × ℂ → ℂ) (p : P) (z : ℂ) := reverse * pull circle f (p,z)
def rotatedDeriv (f : P × ℂ → ℂ) (p : P) (z : ℂ) := reverse * (circle * pull circle (slope f) (p,z))

variable {f : P × ℂ → ℂ} {p : P} {z : ℂ}
  (h : ∀ t : Time, AnalyticAt ℂ f (p,z*circle t))
include h

lemma orbit_eq (t : Time) : orbit f p z t = rotated f p z t := by
  rw [rotated,ContinuousMap.mul_apply,pull_eq h]
  simp [orbit,circle,reverse,wave_apply,signal]

lemma orbit_deriv (t : Time) :
    HasDerivAt (orbit f p z) ((turn • (z • rotatedDeriv f p z - rotated f p z)) t) (t:ℝ) := by
  have he := (slope_deriv (h t)).comp_of_eq (t:ℝ) ((signal_deriv turn t).const_mul z)
    (by rw [circle,wave_apply]; rfl)
  refine ((signal_deriv (-turn) t).mul he).congr_deriv ?_
  simp only [Function.comp_apply,rotatedDeriv,rotated,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,pull_eq h,pull_eq (fun t => slope_hol (h t)),smul_eq_mul]
  simp only [circle,reverse,wave_apply,signal]
  ring

lemma resonance_euler : z * slope (resonance f) (p,z) = resonance f (p,z) := by
  have he := integral_FTC (orbit_deriv h)
  rw [orbit_one,orbit_zero,sub_self,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,
    mul_eq_zero,or_iff_right turn_ne,sub_eq_zero] at he
  have hd := (slope_deriv (mean_hol (b := reverse) h)).unique (mean_deriv h)
  unfold resonance
  rw [hd]
  exact he

lemma invert_hol : AnalyticAt ℂ (invert f) (p,z) := analyticAt_const.mul (mean_hol h)

lemma invert_deriv : slope (invert f) (p,z) = turn * integral (ramp * rotatedDeriv f p z) := by
  have hd := (slope_deriv (invert_hol h)).unique ((mean_deriv (b := ramp*reverse) h).const_mul turn)
  rw [hd,rotatedDeriv,mul_assoc]

lemma invert_euler : z * slope (invert f) (p,z) - invert f (p,z) = f (p,z) - resonance f (p,z) := by
  let U := rotated f p z
  let V := rotatedDeriv f p z
  let G := fun t : ℝ => ((t:ℂ)-1/2)*orbit f p z t
  have hd (t : Time) : HasDerivAt G ((U + turn • (z • (ramp*V) - ramp*U)) t) (t:ℝ) := by
    refine (((ofReal_deriv t).sub_const (1/2)).mul (orbit_deriv h t)).congr_deriv ?_
    rw [orbit_eq h t]
    change 1*U t + ramp t * (turn * (z*V t-U t)) = U t + turn * (z*(ramp t*V t) - ramp t*U t)
    ring
  have ht := integral_FTC hd
  simp only [map_add,map_smul,map_sub,smul_eq_mul,G,Complex.ofReal_zero,Complex.ofReal_one,orbit_one,orbit_zero] at ht
  rw [invert_deriv h,invert,mean,mul_assoc ramp]
  change z*(turn*integral (ramp*V)) - turn*integral (ramp*U) = f (p,z)-integral U
  linear_combination ht

end Hilbert16.Transfer.ODE

