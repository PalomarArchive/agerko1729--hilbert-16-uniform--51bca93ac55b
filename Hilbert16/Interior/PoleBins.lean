module

public import Hilbert16.Interior.PoleSplit
public import Hilbert16.Interior.BinFrame

@[expose] public section

/-!
# Comparable states have pole-free boxes (§12.19)

Only the scale and a member of a fixed finite list
of real bin centers are selected. All complex poles
remain separated on the larger independent state disc.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles
open Scalar Base

def width (H : ℝ) := 1/(4*H)

theorem width_pos {H : ℝ} (hH : 1 ≤ H) : 0 < width H := by
  have h := zero_lt_one.trans_le hH
  unfold width
  positivity

theorem bins {H : ℝ} (hH : 1 ≤ H) :
    ∃ S : Finset ℝ, ∀ u s : ℝ, 0 < u → Comparable H u s →
      0 < s ∧ ∃ t ∈ S, |u/s-t| < width H/2 := by
  have h := zero_lt_one.trans_le hH
  have hδ := half_pos (width_pos hH)
  let U := fun t : ℝ => ball t (width H/2)
  obtain ⟨S,hS⟩ := (isCompact_Icc (a := H⁻¹) (b := H)).elim_finite_subcover U
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion_of_mem x (mem_ball_self hδ))
  refine ⟨S,fun u s hu hs => ?_⟩
  have hh : 0 < s := pos_of_mul_pos_right (hu.trans_le hs.1) h.le
  have he : u/s ∈ Icc H⁻¹ H :=
    ⟨(le_div_iff₀ hh).mpr ((inv_mul_le_iff₀ h).mpr hs.2),(div_le_iff₀ hh).mpr hs.1⟩
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hS he)
  exact ⟨hh,t,ht,hx⟩

def state (s t w u : ℝ) := (u/s-t)/w

theorem state_restore {s t w u : ℝ} (hs : 0 < s) (hw : 0 < w) :
    s*t+s*w*state s t w u = u := by
  unfold state
  field_simp
  ring

theorem state_bound {s t w u : ℝ} (hw : 0 < w) (ht : |u/s-t| < w/2) :
    |state s t w u| < 1/2 := by
  rw [state,abs_div,abs_of_pos hw,div_lt_iff₀ hw]
  linarith

private theorem separation {s t H u : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hc : Comparable H u s)
    (ht : |u/s-t| < width H/2) {z : ℂ} (hz : u ≤ ‖(u:ℂ)-z‖) :
    2*‖(↑(s*width H):ℂ)‖ ≤ ‖(↑(s*t):ℂ)-z‖ := by
  have hw := width_pos hH
  have h := zero_lt_one.trans_le hH
  have he := norm_sub_le ((↑(s*t):ℂ)-z) (↑(s*t-u):ℂ)
  rw [show (↑(s*t):ℂ)-z-↑(s*t-u) = u-z by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at he
  have ha := mul_lt_mul_of_pos_left ht hs
  rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs,mul_sub,mul_div_cancel₀ _ hs.ne'] at ha
  have hb : 4*(s*width H) ≤ u := by
    rw [show 4*(s*width H) = s/H by unfold width; field_simp]
    exact (div_le_iff₀ h).mpr (by simpa [mul_comm] using hc.2)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hs hw)]
  linarith [mul_pos hs hw]

variable {m : ℕ}

theorem comparable_guard {a b : Coeff m} {k : Fin (m+1)} (hl : ListAt a b k)
    {s t H u : ℝ} (hs : 0 < s) (hH : 1 ≤ H) (hc : Comparable H u s)
    (ht : |u/s-t| < width H/2) (r : Ray m)
    (hz : ∀ j : Fin k.val, u ≤ ‖(u:ℂ)-r.poleAt b (index k j)‖) :
    poly (r.translated a b) (↑(s*t)) ≠ 0 ∧
      Guard (denominatorAt (r.translated a b) (↑(s*t)) (↑(s*width H))) := by
  have he : r.sign ≠ 0 := by intro h; have ht := r.unit; simp [h] at ht
  refine guard (Nat.le_of_lt_succ k.isLt) (mul_ne_zero hl.nonzero (pow_ne_zero _ ?_)) ?_ (r.factor hl) ?_
  · exact_mod_cast he
  · exact_mod_cast (mul_pos hs (width_pos hH)).ne'
  exact fun j => separation hs hH hc ht (hz j)

end Hilbert16.Interior.Poles

