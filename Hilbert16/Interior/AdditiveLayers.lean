module

public import Hilbert16.Interior.Fast

@[expose] public section

/-! # Analyticity and boundedness of additive monomials -/

namespace Hilbert16.Interior.Additive

open Set Filter Function
open scoped Topology

noncomputable section

variable {v : Params}

theorem Corner.analytic_width (h : Corner v) : AnalyticAt ℝ width v :=
  h.analytic.2.sub analyticAt_fst

theorem Corner.analytic_line (h : Corner v) (s : ℝ) :
    AnalyticAt ℝ (fun x : Params × ℝ => line x.1 x.2) (v,s) :=
  (analyticAt_fst.comp analyticAt_fst).add ((h.analytic_width.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd)

theorem Corner.analytic_clock (h : Corner v) {w : ℝ} (hw : 0 < w) :
    AnalyticAt ℝ (fun x : Params × ℝ => clock x.1 x.2) (v,w) := by
  have hq : AnalyticAt ℝ (fun x : Params × ℝ => lower x.1) (v,w) := analyticAt_fst.comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun x : Params × ℝ => delta x.1) (v,w) :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hu := (analyticAt_log (div_pos hw h.pos)).comp_of_eq (analyticAt_snd.div hq h.pos.ne') rfl
  exact analyticAt_snd.add ((hd.mul hq).mul hu)

theorem Corner.analytic_fast (h : Corner v) {w : ℝ} (hw : 0 < w) (e : Bool) (r β : ℝ) :
    AnalyticAt ℝ (fun x : Params × ℝ => fast e r β x.1 x.2) (v,w) := by
  have hA : AnalyticAt ℝ (fun x : Params × ℝ => anchor e x.1) (v,w) := by
    cases e
    · exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    exact analyticAt_fst.comp analyticAt_fst
  have he : 0 < anchor e v := by
    cases e
    · exact h.pos.trans_le h.order
    exact h.pos
  have hg := (analyticAt_log (div_pos hw he)).comp_of_eq (analyticAt_snd.div hA he.ne') rfl
  exact ((analyticAt_const.mul hg).add (analyticAt_const.mul ((h.analytic_clock hw).sub hA))).rexp'

def slow (e : Bool) (r : ℝ) (v : Params) (w : ℝ) := fast e 0 (rate e r) v w

theorem Corner.slow_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    (e : Bool) {r : ℝ} (hr : 0 ≤ r) : slow e r v w ≤ Real.exp r := by
  cases e
  · have hi := h.pos.trans_le h.order
    have he := Real.log_le_log (div_pos (h.pos.trans_le hw.1) hi) (div_le_div_of_nonneg_right hw.2 hi.le)
    have hl := he.trans (le_trans (le_abs_self _) h.log_bound)
    simp only [slow,fast,exponent,rate,anchor,Bool.false_eq_true,↓reduceIte,mul_zero,zero_mul,add_zero,
      Real.exp_le_exp]
    exact mul_le_of_le_one_right hr hl
  have hl := Real.log_nonneg ((one_le_div h.pos).mpr hw.1)
  simp only [slow,fast,exponent,rate,anchor,↓reduceIte,mul_zero,neg_zero,zero_mul,add_zero,Real.exp_le_exp]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hl).trans hr

variable {n : ℕ} (E : Profile n) (β : Amplitudes n)

def quick (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * fast (E.endAt i) (E.r i) (β i) v w

def powers (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i * slow (E.endAt i) (E.r i) v w

theorem Corner.quick_bound (h : Corner v) {s : ℝ} (hs : s ∈ Time)
    {a : Amplitudes n} {d : ℝ} (ha : ‖a‖*Real.exp ‖β‖ ≤ d)
    (hβ : ∀ i, |β i| ≤ lower v*E.r i) (i : Fin n) :
    |quick E β a v (line v s) i| ≤ d*layer (E.endAt i) (E.r i) (width v) s := by
  have hi : |a i| * Real.exp |β i| ≤ d :=
    (mul_le_mul (norm_le_pi_norm a i) (Real.exp_le_exp.mpr (norm_le_pi_norm β i))
      (Real.exp_pos _).le (norm_nonneg _)).trans ha
  have hp : 0 < fast (E.endAt i) (E.r i) (β i) v (line v s) := Real.exp_pos _
  rw [quick,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (h.envelope hs _ (E.positive i).le (hβ i)) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (layer_positive ..).le

theorem Corner.powers_bound (h : Corner v) {w : ℝ} (hw : w ∈ Icc (lower v) (upper v))
    {a : Amplitudes n} {d : ℝ} (ha : ‖a‖*Real.exp ‖E.r‖ ≤ d) : ‖powers E a v w‖ ≤ d := by
  have hd := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans ha
  refine (pi_norm_le_iff_of_nonneg hd).mpr fun i => ?_
  have hp : 0 < slow (E.endAt i) (E.r i) v w := Real.exp_pos _
  rw [Real.norm_eq_abs,powers,abs_mul,abs_of_pos hp]
  have hi : E.r i ≤ ‖E.r‖ := (le_abs_self _).trans (norm_le_pi_norm E.r i)
  exact (mul_le_mul (norm_le_pi_norm a i) ((h.slow_bound hw _ (E.positive i).le).trans
    (Real.exp_le_exp.mpr hi)) hp.le (norm_nonneg _)).trans ha

end
end Hilbert16.Interior.Additive
