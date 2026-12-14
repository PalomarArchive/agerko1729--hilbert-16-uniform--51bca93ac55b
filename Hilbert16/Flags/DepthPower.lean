module

public import Hilbert16.Flags.DepthCost

@[expose] public section

/-! Damping at a junction absorbs arbitrary fixed powers
of the reciprocal height wherever the gate varies. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)

variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K)
  (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include S hw

theorem Attains.depth_absorb (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x in m,1/4 ≤ |(P.place x).im| * P.speed i x →
      C / |(P.place x).im|^k ≤ Real.exp (t*P.depthCost i x) := by
  let A := |C| * 4^k
  filter_upwards [S.speed_cap i,(S.grows i).eventually_gt_atTop 0,S.depth_pays hw (A/t) (2*k)] with x hx hs he hb
  let u := |(P.place x).im|
  have hu : 0 < u := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hb) hs.le
  have hd : u⁻¹ ≤ 4*P.rayValue i x^2 := by
    rw [← one_div,div_le_iff₀ hu]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hx hu.le]
  calc
    _ = C*u⁻¹^k := by rw [inv_pow,div_eq_mul_inv]
    _ ≤ |C| * (4*P.rayValue i x^2)^k := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (abs_nonneg _)
    _ = t * (A/t * P.rayValue i x^(2*k)) := by rw [mul_pow,← pow_mul,← mul_assoc t,mul_div_cancel₀ _ ht.ne',← mul_assoc]
    _ ≤ t * P.depthCost i x := mul_le_mul_of_nonneg_left he ht.le
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem Attains.depth_grows : Tendsto (P.depthCost i) m atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  simpa only [pow_zero,mul_one] using S.depth_pays hw C 0

end Hilbert16.Flags.Layout.TargetFamily


