module

public import Hilbert16.CauchyGreen.Mixed

@[expose] public section

/-! Real directional derivatives of an almost holomorphic function
and a holomorphic function that approximates its jet at one point. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response

variable {W V ι : Type}

open CauchyGreen Complex
variable {F G : ℂ → ℂ} {z v : ℂ} {n : ℕ}

def axis (v : ℂ) (n : ℕ) (f : ℂ → ℂ) := (direction v)^[n] f

@[simp] theorem axis_zero : axis v 0 F = F := rfl

theorem axis_next : axis v (n+1) F = direction v (axis v n F) := iterate_succ_apply' _ _ _

theorem axis_smooth (k : ℕ) (hf : ContDiffAt ℝ (↑(k+n):WithTop ℕ∞) F z) :
    ContDiffAt ℝ k (axis v n F) z := by
  induction n generalizing k with
  | zero => exact hf
  | succ n ih =>
    rw [axis_next]
    rw [show k+(n+1)=(k+1)+n by omega] at hf
    exact direction_contDiffAt (by simpa only [Nat.cast_add,Nat.cast_one] using ih (k+1) hf) v

theorem axis_value (hf : ContDiffAt ℝ n F z) :
    axis v n F z = iteratedFDeriv ℝ n F z (fun _ => v) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    rw [show axis v (n+1) F = axis v n (direction v F) from iterate_succ_apply ..,
      ih (direction_contDiffAt hf v),direction_apply hf,iteratedFDeriv_succ_apply_right]
    rfl

theorem axis_bound (hf : ContDiffAt ℝ n F z) (hv : ‖v‖ = 1) :
    ‖axis v n F z‖ ≤ ‖iteratedFDeriv ℝ n F z‖ := by
  rw [axis_value hf]
  simpa [hv] using (iteratedFDeriv ℝ n F z).le_opNorm (fun _ => v)

theorem axis_hol (hf : AnalyticAt ℂ F z) : AnalyticAt ℂ (axis v n F) z := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [axis_next]
    refine (analyticAt_const.mul ih.deriv : AnalyticAt ℂ (fun w => v * deriv (axis v n F) w) z).congr ?_
    filter_upwards [ih.eventually_analyticAt] with w hw
    unfold direction
    rw [(hw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl

theorem axis_sub (hf : ContDiffAt ℝ n F z) (hg : ContDiffAt ℝ n G z) :
    axis v n (F-G) =ᶠ[𝓝 z] axis v n F - axis v n G := by
  filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with w h₁ h₂
  have he : ContDiffAt ℝ n (F-G) w := h₁.sub h₂
  rw [Pi.sub_apply,axis_value he,axis_value h₁,axis_value h₂,iteratedFDeriv_sub_apply h₁ h₂]
  rfl


end Hilbert16.Flags.Response
