module

public import Hilbert16.Transfer.Relative.Profile

@[expose] public section

/-! Multiplicative derivatives preserve the class of
normalized Gevrey profiles. -/

noncomputable section

namespace Hilbert16.Transfer.Relative

open Set Filter Topology Gevrey Slow Cluster.Residue
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Grid} {F : ℂ × Y → ℂ} {H : ℕ → Y → ℂ}
  {c d : ℂ} {v : ℝ} {y : Y} {x : ℂ × Y} {C K : ℝ}

namespace Profile
variable (P : Profile R J F H) (k : ℕ)

def charge := 2048/P.η

lemma charge_large : 1 ≤ P.charge := (le_div_iff₀ P.pos).mpr (by linarith [P.short])
lemma charge_pos : 0 < P.charge := zero_lt_one.trans_le P.charge_large

lemma charge_eq : P.charge*P.radius v = 4*v := by
  unfold charge radius
  field_simp [P.pos.ne']; ring

lemma charge_disk (hc : R.Margin c v) : Grid.width v c ≤ P.charge*P.radius v := by
  rw [P.charge_eq]
  unfold Grid.width
  linarith [hc.pos,mul_le_mul_of_nonneg_left hc.small.le hc.pos.le]

def next : Profile R J (diff F k) (action H k) where
  C := P.charge^k*P.C
  pref := mul_nonneg (pow_nonneg P.charge_pos.le _) P.pref
  K := 2*P.K
  base := (P.toColumn.act k).base
  hol := (P.toColumn.act k).hol
  bound j y hy := ((P.toColumn.act k).bound j y hy).trans
    (major_mono P.pref (mul_nonneg zero_le_two P.base)
      (le_mul_of_one_le_left P.pref (one_le_pow₀ P.charge_large)) le_rfl j)
  η := P.η/2
  pos := half_pos P.pos
  short := (half_le_self P.pos.le).trans P.short
  degree := P.degree+k
  disk {c v} hc {d} hd {y} hy := by
    have hz := P.disc hc hy hd
    have hδ := hc.positive
    have hr := P.radius_pos hc
    have hs := P.disk hc (hd.trans (mul_le_mul_of_nonneg_right (half_le_self P.pos.le) hδ.le)) hy
    refine ⟨diff_hol hs.1 k,(hz.coefficient k).trans ?_⟩
    have hu := pow_le_pow_left₀ hδ.le (P.charge_disk hc) k
    rw [mul_pow] at hu
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg P.pref (pow_nonneg hδ.le P.degree))]
  error {c v} hc hv {d} hd {y} hy N := by
    have hu := P.disc hc hy hd
    have hz := (P.disc_error hc hy hd hv N).coefficient k
    rw [Taylor.term_sub (hu.hol 0 (by simpa using hu.pos.le)) (terms_hol _ _)] at hz
    rw [← diff_terms N k]
    refine hz.trans ?_
    have hp := P.radius_pos hc
    have hh : 1 ≤ P.charge*P.radius v := by rw [P.charge_eq]; linarith [hv.1]
    have ha := one_le_pow₀ (n := k) hh
    rw [mul_pow] at ha
    have hn := major_nonneg P.pref (mul_nonneg P.base (norm_nonneg c)) N
    calc
      _ ≤ P.charge^k*major P.C (P.K*‖c‖) N := by
        rw [div_le_iff₀ (pow_pos hp k)]
        linarith only [mul_le_mul_of_nonneg_left ha hn]
      _ = major (P.charge^k*P.C) (P.K*‖c‖) N := by unfold major; ring
      _ ≤ _ := major_mono (mul_nonneg (pow_nonneg P.charge_pos.le _) P.pref)
        (mul_nonneg P.base (norm_nonneg _)) le_rfl (by linarith [mul_nonneg P.base (norm_nonneg c)]) _

end Profile
end Hilbert16.Transfer.Relative
