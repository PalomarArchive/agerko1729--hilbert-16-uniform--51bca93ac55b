module

public import Hilbert16.Flags.ResponseOverlap

@[expose] public section

/-! Bounded motion at the lower scales preserves derivative
estimates measured at the original parent coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

variable {L b x} (h : Overlap L b x m) (y : β → Point n Y)

def Nearby := ∀ j < b, ∃ C, ∀ᶠ t in m, ‖coord j (y t) - coord j (x t)‖ ≤ C

variable {y} (he : Nearby (b := b) (x := x) (m := m) y) {i : Fin (n+1)} (hi : i < b)
include h he hi

theorem Overlap.near_size : ∀ᶠ t in m, 0 < height i (x t) ∧ height i (x t) / 2 ≤ height i (y t) ∧
    height i (y t) ≤ 2*height i (x t) ∧ ‖coord i (y t)‖ ≤ 2*‖coord i (x t)‖ := by
  obtain ⟨C,hc⟩ := he i hi
  filter_upwards [hc,(h.large i hi.le).eventually_ge_atTop (max 1 (2*C))] with t ht hs
  change max 1 (2*C) ≤ height i (x t) at hs
  rw [max_le_iff] at hs
  have hj := abs_le.mp ((Complex.abs_re_le_norm _).trans ht)
  change -C ≤ height i (y t) - height i (x t) ∧ height i (y t) - height i (x t) ≤ C at hj
  have hx : height i (x t) ≤ ‖coord i (x t)‖ := Complex.re_le_norm _
  have hy := (norm_sub_norm_le (coord i (y t)) (coord i (x t))).trans ht
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Overlap.near_slow : Rate m (height b ∘ x) 0 (coord i ∘ y) := by
  obtain ⟨C,hc⟩ := he i hi
  have hv := (Rate.bounded (h.large b le_rfl) hc).add (h.slow i hi.le) (h.large b le_rfl)
  exact hv.congr (.of_forall fun _ => sub_add_cancel ..)

theorem Overlap.near_growth (C : ℝ) :
    Rate m (height b ∘ x) 0 (fun t => Real.exp (C*(1+height i (y t)))) := by
  refine (h.growth hi (2*|C|)).of_le ?_
  filter_upwards [h.near_size he hi] with t ht
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  calc
    _ ≤ |C| * (1+height i (y t)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [ht.1,ht.2.1])
    _ ≤ |C| * (2*(1+height i (x t))) := mul_le_mul_of_nonneg_left (by linarith [ht.2.2.1]) (abs_nonneg _)
    _ = _ := by ring

theorem Overlap.near_angle : ∀ᶠ t in m, 0 ≤ height i (x t)/‖coord i (x t)‖ ∧
    height i (x t)/‖coord i (x t)‖ ≤ 4 * (height i (y t)/‖coord i (y t)‖) := by
  filter_upwards [h.near_size he hi] with t ht
  have hx : 0 < ‖coord i (x t)‖ := ht.1.trans_le (Complex.re_le_norm _)
  have hy : 0 < ‖coord i (y t)‖ := ((half_pos ht.1).trans_le ht.2.1).trans_le (Complex.re_le_norm _)
  refine ⟨div_nonneg ht.1.le hx.le,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
  nlinarith only [mul_le_mul_of_nonneg_left ht.2.2.2 ht.1.le,mul_le_mul_of_nonneg_right ht.2.1 hx.le]


end Hilbert16.Flags.Response
