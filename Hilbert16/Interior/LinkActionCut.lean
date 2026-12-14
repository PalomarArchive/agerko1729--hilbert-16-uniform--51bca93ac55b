module

public import Hilbert16.Interior.LinkAction
public import Hilbert16.Interior.LargeAnnulus

@[expose] public section

/-! # Self-similarity under restriction in straight action time -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

def cut (y : Plane) (u d : ℝ) : Plane := (d*y.1/stretch y u,y.2/stretch y u)

variable {y : Plane} (h : Region y) {u d t : ℝ}
namespace Region
include h

theorem cut_size (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ (cut y u d).1 ∧ (cut y u d).1 ≤ d*y.1 ∧ |(cut y u d).2| ≤ |y.2| := by
  have hv := mul_nonneg hd h.sign
  refine ⟨div_nonneg hv (Real.exp_pos _).le,div_le_self hv (h.one_le hu),?_⟩
  change |y.2/Real.exp (turn y u)| ≤ _
  rw [abs_div,abs_of_pos (Real.exp_pos _)]
  exact div_le_self (abs_nonneg _) (h.one_le hu)

theorem sliced (hu : 0 ≤ u) (hd : 0 ≤ d) : Region (cut y u d) :=
  ⟨(h.cut_size hu hd).1,(h.cut_size hu hd).2.2.trans_lt h.small⟩

theorem turn_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    turn (cut y u d) t = turn y (u+d*t) - turn y u := by
  have hv : u ≤ u+d*t := le_add_of_nonneg_right (mul_nonneg hd ht)
  have hb := sub_nonneg.mpr (h.mono hu (hu.trans hv) hv)
  refine agrees (h.sliced hu hd).allowed (lt_of_lt_of_le Additive.zero_mem hb) ?_
  have ha := (h.solved hu).2
  have he := (h.solved (hu.trans hv)).2
  change advance (y.2/stretch y u) (turn y (u+d*t) - turn y u) = 1 + d*y.1/stretch y u*t
  unfold advance stretch at *
  rw [Real.exp_sub]
  field_simp
  linarith

theorem stretch_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    stretch (cut y u d) t = stretch y (u+d*t)/stretch y u := by
  unfold stretch; rw [h.turn_cut hu hd ht,Real.exp_sub]

theorem rate_cut (hu : 0 ≤ u) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    clockRate (cut y u d) t = clockRate y (u+d*t)/stretch y u := by
  unfold clockRate; rw [h.stretch_cut hu hd ht,add_div]; rfl

theorem analytic_cut (hu : 0 ≤ u) : AnalyticAt ℝ (fun y => cut y u d) y := by
  have ha := ((h.analytic hu).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).rexp'
  exact ((analyticAt_const.mul analyticAt_fst).div ha (Real.exp_ne_zero _)).prod
    (analyticAt_snd.div ha (Real.exp_ne_zero _))

end Region

def base (up : Bool) (u d : ℝ) := if up then u else 1-(u+d)

theorem base_pos {u d : ℝ} (up : Bool) (hu : u ∈ Time) (hv : u+d ∈ Time) : 0 ≤ base up u d := by
  cases up
  · exact sub_nonneg.mpr hv.2
  exact hu.1

theorem base_side (up : Bool) (u d t : ℝ) :
    side up (u+d*t) = base up u d + d*side up t := by
  cases up <;> simp only [side,base,Bool.false_eq_true,↓reduceIte]
  ring

theorem side_time (up : Bool) {t : ℝ} (ht : t ∈ Time) : side up t ∈ Time := by
  cases up
  · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ht

theorem side_deriv (up : Bool) (t : ℝ) : HasDerivAt (side up) (Additive.slope up 1) t := by
  cases up
  · exact (hasDerivAt_id' t).const_sub 1
  exact hasDerivAt_id' t

theorem side_side (up : Bool) (t : ℝ) : side up (side up t) = t := by cases up <;> simp [side]

end Hilbert16.Interior.Links.Action
