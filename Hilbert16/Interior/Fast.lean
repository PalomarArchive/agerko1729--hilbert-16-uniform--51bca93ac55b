module

public import Hilbert16.Interior.LargeRule

@[expose] public section

/-! # Fast additive profiles and their exponential envelopes (equation 13.16) -/

namespace Hilbert16.Interior.Additive

open Set Filter Function
open scoped Topology

noncomputable section

variable {v : Params}

theorem log_increment {q x y : ℝ} (hq : 0 < q) (hx : q ≤ x) (hy : x ≤ y) :
    0 ≤ Real.log (y/x) ∧ q*Real.log (y/x) ≤ y-x := by
  have h := hq.trans_le hx
  have hl := Real.log_nonneg ((one_le_div h).mpr hy)
  refine ⟨hl,(mul_le_mul_of_nonneg_right hx hl).trans ?_⟩
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (h.trans_le hy) h)) h.le
  rwa [mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at he

theorem Corner.clock_bound (h : Corner v) {x y : ℝ} (hx : lower v ≤ x) (hy : x ≤ y) :
    (y-x)/2 ≤ clock v y - clock v x := by
  obtain ⟨hl,hr⟩ := log_increment h.pos hx hy
  have hi := mul_le_mul_of_nonneg_right (abs_lt.mp h.small).1.le (mul_nonneg h.pos.le hl)
  have ha := (h.pos.trans_le hx).ne'
  have hb := ((h.pos.trans_le hx).trans_le hy).ne'
  rw [Real.log_div hb ha] at hi hr
  unfold clock
  rw [Real.log_div ha h.pos.ne',Real.log_div hb h.pos.ne']
  linarith

theorem Corner.fast_bound (h : Corner v) {x y r β : ℝ} (hx : lower v ≤ x) (hy : x ≤ y)
    (hr : 0 ≤ r) (hβ : β ≤ lower v*r) :
    β*Real.log (y/x) - 4*r*(clock v y-clock v x) ≤ -r*(y-x) := by
  obtain ⟨h₀,h₁⟩ := log_increment h.pos hx hy
  have hr' := mul_le_mul_of_nonneg_left (h.clock_bound hx hy) hr
  linarith [mul_le_mul_of_nonneg_right hβ h₀,mul_le_mul_of_nonneg_left h₁ hr]

def width (v : Params) := upper v-lower v
def line (v : Params) (t : ℝ) := lower v + width v*t

theorem Corner.width_nonneg (h : Corner v) : 0 ≤ width v := sub_nonneg.mpr h.correct.1

theorem Corner.line_mem (h : Corner v) {t : ℝ} (ht : t ∈ Time) :
    line v t ∈ Icc (lower v) (upper v) := by
  have hv := mul_le_of_le_one_right h.width_nonneg ht.2
  have hl := mul_nonneg h.width_nonneg ht.1
  unfold line width at *
  constructor <;> linarith

def anchor (e : Bool) (v : Params) := if e then lower v else corrected v

/-- True means decay from q. The physical fast exponential
rate is four times the envelope rate. -/
def exponent (e : Bool) (r β : ℝ) (v : Params) (w : ℝ) :=
  β*Real.log (w/anchor e v) + rate e (4*r)*(clock v w-anchor e v)

def fast (e : Bool) (r β : ℝ) (v : Params) (w : ℝ) := Real.exp (exponent e r β v w)

theorem Corner.exponent_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    (e : Bool) {r β : ℝ} (hr : 0 ≤ r) (hβ : |β| ≤ lower v*r) :
    exponent e r β v w ≤ |β| - r*(if e then w-lower v else upper v-w) := by
  cases e
  · have ha := (h.pos.trans_le hw.1).ne'
    have hb := (h.pos.trans_le h.order).ne'
    have hc := (h.pos.trans_le h.correct.1).ne'
    have hd := h.fast_bound hw.1 hw.2 hr ((neg_le_abs β).trans hβ)
    have he : β*Real.log (upper v/corrected v) ≤ |β| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound
    rw [Real.log_div hc ha,h.correct.2] at hd
    rw [Real.log_div hc hb] at he
    simp only [exponent,rate,anchor,Bool.false_eq_true,↓reduceIte,Real.log_div ha hb]
    linarith
  have hd := h.fast_bound le_rfl hw.1 hr ((le_abs_self β).trans hβ)
  rw [clock_lower h.pos] at hd
  simp only [exponent,rate,anchor,↓reduceIte]
  linarith [abs_nonneg β]

theorem Corner.envelope (h : Corner v) {t : ℝ} (ht : t ∈ Time) (e : Bool)
    {r β : ℝ} (hr : 0 ≤ r) (hβ : |β| ≤ lower v*r) :
    fast e r β v (line v t) ≤ Real.exp |β| * layer e r (width v) t := by
  have hd := h.exponent_bound (h.line_mem ht) e hr hβ
  have he : (if e then line v t-lower v else upper v-line v t) = width v*side e t := by
    cases e <;> simp [side,line,width]
    ring
  rw [he] at hd
  unfold fast layer
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem threshold {n : ℕ} (E : Profile n) (β : Amplitudes n) :
    ∃ q > 0, ∀ i, |β i| ≤ q*E.r i := by
  let q := 1 + ‖fun i => β i / E.r i‖
  refine ⟨q,by unfold q; positivity,fun i => (div_le_iff₀ (E.positive i)).mp ?_⟩
  have h := norm_le_pi_norm (fun i => β i / E.r i) i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (E.positive i)] at h
  unfold q
  linarith

end
end Hilbert16.Interior.Additive
