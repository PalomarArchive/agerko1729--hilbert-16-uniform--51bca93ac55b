module

public import Hilbert16.Interior.LargeAnnulus

@[expose] public section

/-! # Affine action and monomial graphs for an additive annulus -/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

def affine (w : ℝ × Plane) := (w.2.1,w.2.2+w.1*Real.log (w.2.2/w.2.1),w.1/w.2.1)

structure Positive (w : ℝ × Plane) : Prop where
  pos : 0 < w.2.1
  up : w.2.1 < w.2.2
  small : |w.1/w.2.1| < 1/2

variable {w : ℝ × Plane}

theorem Positive.analytic (h : Positive w) : AnalyticAt ℝ affine w := by
  have ha : AnalyticAt ℝ (fun x : ℝ × Plane => x.2.1) w := analyticAt_fst.comp analyticAt_snd
  have hb : AnalyticAt ℝ (fun x : ℝ × Plane => x.2.2) w := analyticAt_snd.comp analyticAt_snd
  have hc := (analyticAt_log (div_pos (h.pos.trans h.up) h.pos)).comp_of_eq (hb.div ha h.pos.ne') rfl
  exact ha.prod ((hb.add (analyticAt_fst.mul hc)).prod (analyticAt_fst.div ha h.pos.ne'))

theorem Positive.delta_eq (h : Positive w) : delta (affine w)*lower (affine w) = w.1 :=
  div_mul_cancel₀ _ h.pos.ne'

theorem Positive.clock_eq (h : Positive w) : clock (affine w) w.2.2 = corrected (affine w) := by
  rw [clock,h.delta_eq]
  rfl

theorem Positive.lower_lt (h : Positive w) : lower (affine w) < corrected (affine w) := by
  have hg : 0 < lower (affine w) := h.pos
  have hd : |delta (affine w)| < 1 := h.small.trans (by norm_num)
  rw [← h.clock_eq,← clock_lower hg]
  exact clock_mono hg hd (mem_Ici.mpr le_rfl) h.up.le h.up

theorem Positive.corner (h : Positive w) : Corner (affine w) := ⟨h.pos,h.lower_lt.le,h.small⟩

theorem Positive.endpoint (h : Positive w) : upper (affine w) = w.2.2 :=
  h.corner.unique h.up.le h.clock_eq

theorem Positive.width_eq (h : Positive w) : width (affine w) = w.2.2-w.2.1 := by
  rw [width,h.endpoint]
  rfl

theorem Positive.line_eq (h : Positive w) (t) : line (affine w) t = w.2.1 + (w.2.2-w.2.1)*t := by
  rw [line,h.width_eq]
  rfl

def monomial (r β γ w : ℝ) := Real.exp (β*Real.log w + r*(w+γ*Real.log w))

def normalize (e : Bool) (r β : ℝ) (v : Params) :=
  Real.exp (β*Real.log (anchor e v) + rate e (4*r)*(anchor e v+delta v*lower v*Real.log (lower v)))

variable {v : Params}

theorem Corner.anchor_pos (h : Corner v) (e : Bool) : 0 < anchor e v := by
  cases e
  · exact h.pos.trans_le h.order
  exact h.pos

theorem Corner.analytic_normalize (h : Corner v) (e : Bool) (r β : ℝ) :
    AnalyticAt ℝ (normalize e r β) v := by
  have ha : AnalyticAt ℝ (anchor e) v := by
    cases e
    · exact analyticAt_fst.comp analyticAt_snd
    exact analyticAt_fst
  have hb : AnalyticAt ℝ lower v := analyticAt_fst
  have hd : AnalyticAt ℝ delta v := analyticAt_snd.comp analyticAt_snd
  have hc := (analyticAt_log (h.anchor_pos e)).comp ha
  have hh := (analyticAt_log h.pos).comp hb
  exact ((analyticAt_const.mul hc).add (analyticAt_const.mul (ha.add ((hd.mul hb).mul hh)))).rexp'

theorem Corner.normalize_eq (h : Corner v) (e : Bool) (r β : ℝ) {t : ℝ} (ht : 0 < t) :
    normalize e r β v * fast e r β v t = monomial (rate e (4*r)) β (delta v*lower v) t := by
  unfold normalize fast exponent clock monomial
  rw [← Real.exp_add,Real.log_div ht.ne' (h.anchor_pos e).ne',Real.log_div ht.ne' h.pos.ne']
  congr 1
  ring

theorem Corner.normalize_bound (h : Corner v) (e : Bool) (r β : ℝ) :
    normalize e r β v ≤ Real.exp |β| *
      monomial (rate e (4*r)) β (delta v*lower v) (peak e (lower v,upper v)) := by
  cases e
  · rw [show peak false _ = upper v from rfl,← h.normalize_eq false r β (h.pos.trans_le h.correct.1)]
    have hb : -|β| ≤ β*Real.log (upper v/corrected v) := by
      apply (abs_le.mp ?_).1
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound
    have he : 1 ≤ Real.exp |β| * fast false r β v (upper v) := by
      simp only [fast,exponent,anchor,Bool.false_eq_true,↓reduceIte,h.correct.2,sub_self,mul_zero,
        add_zero,← Real.exp_add,Real.one_le_exp_iff]
      linarith
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (Real.exp_pos _).le he
  change normalize true r β v ≤ Real.exp |β| * normalize true r β v
  exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (abs_nonneg _))

end
end Hilbert16.Interior.Additive
