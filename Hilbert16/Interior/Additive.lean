module

public import Hilbert16.Interior.RootRules

@[expose] public section

/-!
# The corrected endpoint of an additive passage (§13.2.2)

The implicit variable s is log(p/q). We solve
`exp s + δ s = Q/q` on a branch extending across
Q = q, so analyticity at the bounded corners is
proved for the same function used on the open domain.
-/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function
open scoped Topology

noncomputable section

def advance (d s : ℝ) := Real.exp s + d*s

def branch := Ioi (Real.log (1/2:ℝ))

theorem zero_mem : (0:ℝ) ∈ branch := Real.log_neg (by norm_num) (by norm_num)

theorem deriv_advance (d s : ℝ) : HasDerivAt (advance d) (Real.exp s+d) s :=
  ((Real.hasDerivAt_exp s).add ((hasDerivAt_id' _).const_mul d)).congr_deriv (by rw [mul_one])

theorem velocity_pos {d s : ℝ} (hd : -(1/2:ℝ) < d) (hs : s ∈ branch) : 0 < Real.exp s+d := by
  have hu := Real.exp_lt_exp.mpr hs
  rw [Real.exp_log (by norm_num)] at hu
  linarith

theorem advance_mono {d : ℝ} (hd : -(1/2:ℝ) < d) : StrictMonoOn (advance d) branch :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (fun s _ => (deriv_advance _ s).continuousAt.continuousWithinAt)
    (fun s hs => (deriv_advance d s).deriv.symm ▸ velocity_pos hd (interior_subset hs))

theorem reachable {d y : ℝ} (hd : -(1/2:ℝ) < d) (hy : 1 ≤ y) :
    ∃ s ∈ branch, advance d s = y := by
  have h : 0 ≤ 2*y := by linarith
  have hk := mul_le_mul_of_nonneg_right hd.le h
  have hi : y ≤ advance d (2*y) := by unfold advance; linarith [Real.add_one_le_exp (2*y)]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc h
    (show ContinuousOn (advance d) _ from fun s _ => (deriv_advance _ _).continuousAt.continuousWithinAt)
    ⟨by simpa [advance] using hy,hi⟩
  exact ⟨s,lt_of_lt_of_le zero_mem hs.1,he⟩

def logSpan (v : Plane) := Classical.epsilon (fun s => s ∈ branch ∧ advance v.2 s = v.1)

theorem solved {v : Plane} (hd : -(1/2:ℝ) < v.2) (hy : 1 ≤ v.1) :
    logSpan v ∈ branch ∧ advance v.2 (logSpan v) = v.1 :=
  Classical.epsilon_spec (reachable hd hy)

theorem agrees {v : Plane} {s : ℝ} (hd : -(1/2:ℝ) < v.2) (hs : s ∈ branch)
    (he : advance v.2 s = v.1) : logSpan v = s := by
  have h : logSpan v ∈ branch ∧ advance v.2 (logSpan v) = v.1 :=
    Classical.epsilon_spec (show ∃ t, t ∈ branch ∧ advance v.2 t = v.1 from ⟨s,hs,he⟩)
  exact (advance_mono hd).injOn h.1 hs (h.2.trans he.symm)

theorem analytic_logSpan {v : Plane} (hd : -(1/2:ℝ) < v.2) (hy : 1 ≤ v.1) :
    AnalyticAt ℝ logSpan v := by
  let s := logSpan v
  obtain ⟨hs,he⟩ := solved hd hy
  let F := fun q : Plane × ℝ => advance q.1.2 q.2 - q.1.1
  have hf : AnalyticAt ℝ F (v,s) :=
    (analyticAt_snd.rexp'.add ((analyticAt_snd.comp analyticAt_fst).mul analyticAt_snd)).sub
      (analyticAt_fst.comp analyticAt_fst)
  have hv : deriv (fun t => F (v,t)) s ≠ 0 :=
    ((deriv_advance v.2 s).sub_const v.1).deriv.symm ▸ (velocity_pos hd hs).ne'
  obtain ⟨g,hg₀,hg,heq,_⟩ := Dulac.analytic_event hf hv
  apply hg.congr
  have h₀ : F (v,s) = 0 := sub_eq_zero.mpr he
  have hz : g v ∈ branch := hg₀.symm ▸ hs
  filter_upwards [heq,hg.continuousAt (isOpen_Ioi.mem_nhds hz),continuousAt_snd (Ioi_mem_nhds hd)]
    with w hw hg' hd'
  exact (agrees hd' hg' (sub_eq_zero.mp (hw.trans h₀))).symm

abbrev Params := ℝ × ℝ × ℝ

def lower (v : Params) := v.1
def corrected (v : Params) := v.2.1
def delta (v : Params) := v.2.2
def span (v : Params) := logSpan (corrected v/lower v,delta v)
def upper (v : Params) := lower v * Real.exp (span v)

def clock (v : Params) (w : ℝ) := w + delta v * lower v * Real.log (w/lower v)

structure Corner (v : Params) : Prop where
  pos : 0 < lower v
  order : lower v ≤ corrected v
  small : |delta v| < 1/2

variable {v : Params}

theorem Corner.span (h : Corner v) :
    0 ≤ span v ∧ advance (delta v) (span v) = corrected v/lower v := by
  have hd := (abs_lt.mp h.small).1
  have hy := (one_le_div h.pos).mpr h.order
  obtain ⟨ha,hb⟩ := solved (v := (corrected v/lower v,delta v)) hd hy
  exact ⟨((advance_mono hd).le_iff_le zero_mem ha).mp (by rw [hb]; simpa [advance] using hy),hb⟩

theorem Corner.analytic (h : Corner v) : AnalyticAt ℝ Additive.span v ∧ AnalyticAt ℝ upper v := by
  have ha := analytic_logSpan (v := (corrected v/lower v,delta v))
    (abs_lt.mp h.small).1 ((one_le_div h.pos).mpr h.order)
  have hs : AnalyticAt ℝ Additive.span v := ha.comp_of_eq
    (((analyticAt_fst.comp analyticAt_snd).div analyticAt_fst h.pos.ne').prod
      (analyticAt_snd.comp analyticAt_snd)) rfl
  exact ⟨hs,analyticAt_fst.mul hs.rexp'⟩

theorem Corner.correct (h : Corner v) :
    lower v ≤ upper v ∧ clock v (upper v) = corrected v := by
  refine ⟨le_mul_of_one_le_right h.pos.le (Real.one_le_exp h.span.1),?_⟩
  rw [clock,upper,mul_div_cancel_left₀ _ h.pos.ne',Real.log_exp]
  have hu := (eq_div_iff h.pos.ne').mp h.span.2
  unfold advance at hu
  linarith

end
end Hilbert16.Interior.Additive
