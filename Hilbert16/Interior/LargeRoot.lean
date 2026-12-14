module

public import Hilbert16.Interior.AdditiveRange
public import Hilbert16.Interior.Residual
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# The large-action root rule G (equation 13.15)

Use a logarithmic parametrization of the whole action
interval. The resonant damping has the correct sign in
either chosen traversal. The profile exponent can have
either sign, independently of the traversal.
-/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

def endUnit (r : ℝ) (v : Params) := Real.exp (r*Real.log (upper v/corrected v))

def point (up : Bool) (v : Params) (t : ℝ) :=
  lower v * Real.exp (span v * side up t)

variable {v : Params}

theorem Corner.endUnit_bound (h : Corner v) (r : ℝ) : endUnit r v ≤ Real.exp |r| := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h.log_bound

theorem Corner.analytic_endUnit (h : Corner v) (r : ℝ) : AnalyticAt ℝ (endUnit r) v := by
  have hq := h.pos.trans_le h.order
  have hp := h.pos.trans_le h.correct.1
  have hg : AnalyticAt ℝ (fun u => upper u/corrected u) v :=
    h.analytic.2.div (analyticAt_fst.comp analyticAt_snd) hq.ne'
  exact (analyticAt_const.mul ((analyticAt_log (div_pos hp hq)).comp_of_eq hg rfl)).rexp'

theorem Corner.point_mem (h : Corner v) (up : Bool) {s : ℝ} (hs : s ∈ Time) :
    point up v s ∈ Icc (lower v) (upper v) := by
  have ht : side up s ∈ Time := by
    cases up
    · exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    exact hs
  refine ⟨le_mul_of_one_le_right h.pos.le (Real.one_le_exp (mul_nonneg h.span.1 ht.1)),?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right h.span.1 ht.2)) h.pos.le

abbrev Input (Q : Type) (n : ℕ) := Q × Amplitudes n × Params

variable {Q : Type} {n : ℕ} (E : Profile n) (up : Bool)

def rescale (v : Params) (a : Amplitudes n) (i : Fin n) :=
  if E.endAt i = up then a i else a i * endUnit (E.r i) v

def slope (L : ℝ) := if up then L else -L

def kernel : Residual (Input Q n) Q n where
  ordinary u := u.1.1
  fast u := E.val (rescale E up u.1.2.2 u.1.2.1) (span u.1.2.2) u.2.1
  factor u := slope up (span u.1.2.2)
  damping u := span u.1.2.2 * (point up u.1.2.2 u.2.1 + delta u.1.2.2 * lower u.1.2.2)

def cap (d : ℝ) := d / Real.exp ‖E.r‖

theorem rescale_bound (h : Corner v) {a : Amplitudes n} {d : ℝ} (ha : ‖a‖ ≤ cap E d) (i : Fin n) :
    |rescale E up v a i| ≤ d := by
  have hd : ‖a‖*Real.exp ‖E.r‖ ≤ d := (le_div_iff₀ (Real.exp_pos _)).mp ha
  have hi : |a i| ≤ ‖a‖ := norm_le_pi_norm a i
  unfold rescale
  split
  · exact hi.trans ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))).trans hd)
  have hu : 0 < endUnit (E.r i) v := Real.exp_pos _
  rw [abs_mul,abs_of_pos hu]
  exact (mul_le_mul hi ((h.endUnit_bound _).trans (Real.exp_le_exp.mpr (norm_le_pi_norm E.r i)))
    hu.le (norm_nonneg _)).trans hd

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg Q n → ℝ} {K : Set Q}
  {ρ R : ℝ} (G : Envelope f K ρ R E)

theorem valid_at {w : Input Q n} (h : Corner w.2.2) (hk : w.1 ∈ K) (ha : ‖w.2.1‖ ≤ cap E G.cap)
    {u : Plane} (hu : u ∈ Strip R) : Residual.At G (kernel E up) w (span w.2.2) u := by
  let x := (w,u)
  have hv : AnalyticAt ℝ (fun q : Input Q n × Plane => q.1.2.2) x :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hq : AnalyticAt ℝ (fun q : Input Q n × Plane => lower q.1.2.2) x := analyticAt_fst.comp hv
  have hL := h.analytic.1.comp_of_eq hv rfl
  have ht : AnalyticAt ℝ (fun q : Input Q n × Plane => q.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hs : AnalyticAt ℝ (fun q : Input Q n × Plane => side up q.2.1) x := by
    cases up
    · exact analyticAt_const.sub ht
    exact ht
  have hr : AnalyticAt ℝ (fun q : Input Q n × Plane => rescale E up q.1.2.2 q.1.2.1) x := by
    have hh : AnalyticAt ℝ (fun q : Input Q n × Plane => q.1.2.1) x :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    refine analyticAt_pi_iff.mpr fun i => ?_
    have hi := analyticAt_pi_iff.mp hh i
    unfold rescale
    split
    · exact hi
    exact hi.mul ((h.analytic_endUnit _).comp_of_eq hv rfl)
  refine ⟨analyticAt_fst.comp analyticAt_fst,E.analytic_val hr hL ht,?_,
    hL.mul ((hq.mul (hL.mul hs).rexp').add ((analyticAt_snd.comp (analyticAt_snd.comp hv)).mul hq)),
    hk,?_,?_,?_⟩
  · cases up
    · exact hL.neg
    exact hL
  · refine G.controls fun i => ?_
    simp only [kernel,Profile.val,abs_mul,abs_of_pos (layer_positive ..)]
    exact mul_le_mul_of_nonneg_right (rescale_bound E up h ha i) (layer_positive ..).le
  · cases up <;> simp [kernel,slope,abs_of_nonneg h.span.1]
  have hp := (h.point_mem up hu.1).1
  have he := mul_lt_mul_of_pos_right (abs_lt.mp h.small).1 h.pos
  exact mul_nonneg h.span.1 (by linarith [h.pos])

theorem solve [CompleteSpace Q] {w : Input Q n} {u : ℝ} (h : Corner w.2.2) (hk : w.1 ∈ K)
    (ha : ‖w.2.1‖ ≤ cap E G.cap) (hu : |u| ≤ G.cap) :
    (w,u) ∈ valid ((kernel E up).field f) ∧ (∀ t ∈ Time, |solution ((kernel E up).field f) (w,u) t| < R) ∧
      AnalyticAt ℝ (endpoint ((kernel E up).field f)) (w,u) :=
  Residual.solve h.span.1 hu (fun _ hx => valid_at E up G h hk ha hx)

end
end Hilbert16.Interior.Additive
