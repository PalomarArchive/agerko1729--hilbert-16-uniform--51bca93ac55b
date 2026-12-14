module

public import Hilbert16.Interior.SectorSalient
public import Hilbert16.Transfer.Gevrey.GeomJets

@[expose] public section

/-! Stability of the geometric envelope under displacement of the
slow argument and a smaller displacement of the amplitude. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.Sector
variable {s u b : ℝ} {z w x y : ℂ} {n : ℕ}

lemma spread_small (hs : s ≤ 1) (hw : 1/2 ≤ ‖w‖) : spread s n w ≤ 1+2*(n:ℝ) := by
  have hh := le_max_left 1 ((n:ℝ)/‖w‖)
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg hh) hs)
  rw [Real.exp_log (zero_lt_one.trans_le hh)] at he
  refine he.trans (max_le (by simp) ?_)
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℝ) by positivity)]

lemma spread_move (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 < ‖z‖) (hw : ‖z‖ ≤ 5/4*‖w‖) :
    spread s n w ≤ 5/4*spread s n z := by
  have hp : 0 < ‖w‖ := by linarith
  have hq : (0:ℝ) < 5/4 := by norm_num
  let a := max 1 ((n:ℝ)/‖z‖)
  let c := max 1 ((n:ℝ)/‖w‖)
  have ha : 1 ≤ a := le_max_left _ _
  have hc : 1 ≤ c := le_max_left _ _
  have h : c ≤ 5/4*a := by
    refine max_le (by linarith) (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 _) hq.le))
    rw [← mul_div_assoc,div_le_div_iff₀ hp hz]
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℝ) by positivity)]
  have ht := Real.log_le_log (zero_lt_one.trans_le hc) h
  rw [Real.log_mul hq.ne' (zero_lt_one.trans_le ha).ne'] at ht
  have he : s*Real.log c ≤ Real.log (5/4) + s*Real.log a := by
    linarith [mul_le_mul_of_nonneg_left ht hs,mul_le_of_le_one_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)) hs']
  have hh := Real.exp_le_exp.mpr he
  rwa [Real.exp_add,Real.exp_log hq] at hh

lemma Envelope.move (h : Envelope s u z x) (hs : s ≤ 1) (hz : 1 ≤ ‖z‖)
    (hw : 1/2 ≤ ‖w‖) (hr : ‖z‖ ≤ 5/4*‖w‖) (hn : (n:ℝ)<u)
    (hy : ‖y-x‖*(1+2*(n:ℝ)) ≤ 1) : ‖y‖*spread s n w ≤ 12 := by
  have hp : 0 ≤ spread s n w := (Real.exp_pos _).le
  have he : ‖x‖*spread s n w ≤ 10 := by
    rcases le_total 0 s with h'|h'
    · linarith only [h.growth _ hn,mul_le_mul_of_nonneg_left (spread_move (n:=n) h' hs (by linarith) hr) (norm_nonneg x)]
    have hh : spread s n w ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h' (Real.log_nonneg (le_max_left _ _)))
    linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg x),h.small]
  linarith [mul_le_mul_of_nonneg_right (norm_sub_norm_le y x) hp,
    mul_le_mul_of_nonneg_left (spread_small (n:=n) hs hw) (norm_nonneg (y-x))]

lemma Row.shifted_piece {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {J : Set Z} {a : Z} {σ : Bool} (H : Row J b s) (hw : w ∈ (half σ b).region) (ha : a ∈ J)
    (hy : ‖y‖*spread s n w ≤ 12) : ‖y^n * H.fn σ n (w,a)‖ ≤ Gevrey.geom H.B n := by
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (H.bound _ _ hw ha) (by positivity)).trans ?_
  rw [spreading,mul_assoc H.B,mul_left_comm _ H.B,← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold spread; positivity) (by linarith) n) H.pos.le

end Hilbert16.Transfer.Sector
