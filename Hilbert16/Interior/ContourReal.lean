module

public import Hilbert16.Interior.ContourInverse
public import Hilbert16.Interior.LinkAction

@[expose] public section

/-! # The complex action on the ordered positive real interval -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {q δ z : ℝ}

theorem real_node (hq : 0 < q) (hz : q ≤ z) (hd : |δ| ≤ width) : Node q δ z := by
  refine ⟨.inl hq,.inl (hq.trans_le hz),?_,?_⟩
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,abs_of_pos (hq.trans_le hz)]
    linarith
  simpa using hd

theorem real_turn (hq : 0 < q) (hz : q ≤ z) (hd : |δ| ≤ width) :
    turn q δ z = (↑(Additive.logSpan (z/q,δ)) : ℂ) := by
  have h := real_node hq hz hd
  have hk : diff q z = ↑(Real.log z - Real.log q) := by
    rw [diff,Complex.ofReal_sub,Complex.ofReal_log hq.le,Complex.ofReal_log (hq.trans_le hz).le]
  have hv : ratio q δ z = ↑(δ*q/z) := by simp [ratio]
  have hi : (offset q δ z).im = 0 :=
    principal.real h.valid (by simp [input,hv]) (by simp [input,hv,hk])
  let t := (turn q δ z).re
  have ht : turn q δ z = (t:ℂ) := Complex.ext rfl (by simp [turn,hk,hi])
  have hs : loc q δ z = ↑(q*Real.exp t) := by rw [h.position,ht,Complex.ofReal_mul,Complex.ofReal_exp]
  have he := h.eqn
  rw [ht,hs,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_inj] at he
  have hb := h.bounds.1
  rw [hs,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hq.trans_le hz),
    abs_of_pos (mul_pos hq (Real.exp_pos _))] at hb
  have ha : (1/2:ℝ) < Real.exp t := lt_of_mul_lt_mul_left (by linarith : q*(1/2) < q*Real.exp t) hq.le
  have hr : t ∈ Additive.branch := (Real.log_lt_iff_lt_exp (by norm_num)).mpr ha
  have hδ : -(1/2:ℝ) < δ := by unfold width at hd; linarith [principal.small,neg_le_of_abs_le hd]
  have hg : Additive.logSpan (z/q,δ) = t :=
    Additive.agrees hδ hr ((eq_div_iff hq.ne').mpr (by unfold Additive.advance; linarith))
  rw [ht,hg]

theorem clock_real (v : Additive.Params) (h : Additive.Corner v) (hd : |Additive.delta v| ≤ width)
    {t : ℝ} (ht : 0 ≤ t) :
    turn (Additive.lower v) (Additive.delta v) (↑(Additive.lower v+Links.Action.length v*t)) =
      (Links.Action.turn (Links.Action.params v) t:ℂ) := by
  have hl : 0 ≤ Links.Action.length v := sub_nonneg.mpr h.order
  rw [real_turn h.pos (le_add_of_nonneg_right (mul_nonneg hl ht)) hd]
  have he : (Additive.lower v+Links.Action.length v*t)/Additive.lower v = 1+Links.Action.length v/Additive.lower v*t := by
    field_simp [h.pos.ne']
  rw [he]
  rfl

end Hilbert16.Interior.Contour
