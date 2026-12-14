module

public import Hilbert16.Flags.ResponseAxes

@[expose] public section

/-! At each trial point the holomorphic comparison can
be different. No derivative of this choice is used. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response

variable {W V ι : Type}

open CauchyGreen Complex
variable {F G : ℂ → ℂ} {z v : ℂ} {n : ℕ}

theorem axis_entry (hf : ContDiffAt ℝ (n+1) F z) (w : ℂ) :
    direction w (axis v n F) z = iteratedFDeriv ℝ (n+1) F z (Fin.cons w fun _ => v) := by
  induction n generalizing F with
  | zero => simp [direction]
  | succ n ih =>
    rw [show axis v (n+1) F = axis v n (direction v F) from iterate_succ_apply ..,
      ih (by simpa only [Nat.cast_succ] using direction_contDiffAt hf v),direction_apply hf,
      iteratedFDeriv_succ_apply_right (f := F)]
    rw [Fin.cons_last]
    have hh : Fin.init (Fin.cons w (fun _ => v) : Fin (n+1+1) → ℂ) = Fin.cons w (fun _ => v) := by
      funext i; cases i using Fin.cases <;> simp [Fin.init]
    rw [hh]

theorem direction_axis_le (hf : ContDiffAt ℝ (n+1) F z) (hv : ‖v‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖direction w (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) F z‖ := by
  rw [axis_entry hf]
  simpa [Fin.prod_univ_succ,hv,hw] using
    (iteratedFDeriv ℝ (n+1) F z).le_opNorm (Fin.cons w fun _ => v)

theorem axis_bar_le (hf : ContDiffAt ℝ (n+1) F z) (hv : ‖v‖ = 1) :
    ‖dbar (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) F z‖ := by
  have hx := direction_axis_le hf hv (w := 1) norm_one
  have hy := direction_axis_le hf hv norm_I
  change ‖(direction 1 (axis v n F) z + I * direction I (axis v n F) z) / 2‖ ≤ _
  rw [norm_div]
  have he := norm_add_le (direction 1 (axis v n F) z) (I * direction I (axis v n F) z)
  rw [norm_mul,norm_I,one_mul] at he
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith

theorem axis_diff (hf : ContDiffAt ℝ (n+1) F z) : DifferentiableAt ℝ (axis v n F) z := by
  refine (axis_smooth 1 (v := v) ?_).differentiableAt (by norm_num)
  simpa [Nat.cast_add,add_comm] using hf

theorem axis_defect (hf : ContDiffAt ℝ (n+1) F z) (hg : AnalyticAt ℂ G z) (hv : ‖v‖ = 1) :
    ‖dbar (axis v n F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) (F-G) z‖ := by
  have ht : ContDiffAt ℝ (n+1) G z := hg.restrictScalars.contDiffAt
  have he := axis_sub (v := v) (n := n) (hf.of_le (le_add_of_nonneg_right zero_le_one))
    (ht.of_le (le_add_of_nonneg_right zero_le_one))
  have eq : dbar (axis v n (F-G)) z = dbar (axis v n F) z - dbar (axis v n G) z := by
    unfold dbar
    rw [he.fderiv_eq, fderiv_sub (axis_diff hf) (axis_diff ht)]
    simp only [sub_apply]; ring
  rw [dbar_eq_zero (axis_hol hg).differentiableAt,sub_zero] at eq
  rw [← eq]
  exact axis_bar_le (hf.sub ht) hv


end Hilbert16.Flags.Response
