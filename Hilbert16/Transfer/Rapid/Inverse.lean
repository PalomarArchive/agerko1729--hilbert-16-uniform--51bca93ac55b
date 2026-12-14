module

public import Hilbert16.Transfer.Rapid.Fee
public import Hilbert16.Transfer.Relative.Contact

@[expose] public section

/-! The reciprocal stays in a transverse region throughout
the complex slope disk, uniformly in the size of the slope. -/

noncomputable section
namespace Hilbert16.Transfer.Cluster.Rapid
open Complex Residue
variable {R : Grid} {c d : ℂ} {v : ℝ}

lemma reciprocal_im (d : ℂ) : |(d⁻¹).im| = |d.im|/‖d‖^2 := by
  rw [inv_im,normSq_eq_norm_sq,abs_div,abs_neg,abs_of_nonneg (sq_nonneg ‖d‖)]

lemma reciprocal_re (d : ℂ) : (d⁻¹).re = d.re/‖d‖^2 := by
  rw [inv_re,normSq_eq_norm_sq]

lemma good_small (h : R.Good d) : ‖d‖ < 1/8 := (le_mul_of_one_le_left (norm_nonneg _) R.one).trans_lt h.1

lemma good_side (h : R.Good d) (hd : |d.im| ≤ ‖d‖/2) : ‖d‖/2 ≤ d.re := by
  have ha := norm_le_abs_re_add_abs_im d
  rw [abs_of_nonneg (show 0 ≤ d.re by
    by_contra! hh
    rw [abs_of_neg hh] at ha
    linarith [h.2,norm_nonneg d])] at ha
  linarith

lemma vertical_inverse (h : R.Good d) (hn : d ≠ 0) (hv : Grid.vertical d) : 4 < |(d⁻¹).im| := by
  have hp := norm_pos_iff.mpr hn
  rw [reciprocal_im,lt_div_iff₀ (pow_pos hp _)]
  unfold Grid.vertical at hv
  linarith only [hv,mul_lt_mul_of_pos_right (good_small h) hp]

lemma strong_inverse (h : R.Good d) (hn : d ≠ 0) : 4 < (d⁻¹).re ∨ 4 < |(d⁻¹).im| := by
  rcases le_total (‖d‖/2) |d.im| with hv|hv
  · exact Or.inr (vertical_inverse h hn hv)
  left
  have hp := norm_pos_iff.mpr hn
  rw [reciprocal_re,lt_div_iff₀ (pow_pos hp _)]
  linarith only [good_side h hv,mul_lt_mul_of_pos_right (good_small h) hp]

lemma disk (hc : R.Margin c v) (hd : ‖d-c‖ ≤ 2*Grid.width v c) : Region (v/128) d⁻¹ := by
  obtain ⟨hg,ha,hh⟩ := hc.disc hd
  have hn : d ≠ 0 := by intro h; simpa [h] using abs_pos.mp (hc.positive.trans ha)
  have hv : ‖d‖^2 ≤ ‖c‖ := by
    linarith [mul_le_mul_of_nonneg_right (good_small hg).le (norm_nonneg d),norm_nonneg c]
  refine ⟨by linarith [hc.pos],by linarith [hc.short],?_,strong_inverse hg hn⟩
  rw [reciprocal_im,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hn) _)]
  unfold Grid.width at ha
  linarith [mul_le_mul_of_nonneg_left hv hc.pos.le]

lemma disk_contact (hc : R.Margin c v) (hv : Grid.Contact c v) (hd : ‖d-c‖ ≤ 2*Grid.width v c) :
    4 ≤ |(d⁻¹).im| := by
  obtain ⟨hg,ha,hh⟩ := hc.disc hd
  have hn : d ≠ 0 := by intro h; simpa [h] using abs_pos.mp (hc.positive.trans ha)
  exact (vertical_inverse hg hn (hv.disc hc hd)).le

end Hilbert16.Transfer.Cluster.Rapid

