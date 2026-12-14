module

public import Hilbert16.Interior.AdditiveRange

@[expose] public section

/-! # Straight corrected-action time in either traversal -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive

theorem inverse_rate {δ x : ℝ} (hδ : -(1/2:ℝ) < δ) (hx : 1 ≤ x) :
    HasDerivAt (fun t => logSpan (t,δ)) (Real.exp (logSpan (x,δ))+δ)⁻¹ x := by
  let u := logSpan (x,δ)
  obtain ⟨hu,hv⟩ := solved (v := (x,δ)) hδ hx
  let f := fun t => logSpan (t,δ)
  have hh : AnalyticAt ℝ f x :=
    (analytic_logSpan (v := (x,δ)) hδ hx).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd := hh.differentiableAt.hasDerivAt
  have he : f ∘ advance δ =ᶠ[𝓝 u] id :=
    (isOpen_Ioi.eventually_mem hu).mono fun _ hs => agrees hδ hs rfl
  have ha : HasDerivAt f (deriv f x) (advance δ u) := by rwa [hv]
  have hm := ((ha.comp u (deriv_advance δ u)).congr_of_eventuallyEq he.symm).unique (hasDerivAt_id u)
  refine hd.congr_deriv ?_
  rw [← one_div,eq_div_iff (velocity_pos hδ hu).ne']
  exact hm

def length (v : Params) := corrected v - lower v
def params (v : Params) : Plane := (length v / lower v,delta v)

structure Region (y : Plane) : Prop where
  sign : 0 ≤ y.1
  small : |y.2| < 1/2

def turn (y : Plane) (t : ℝ) := logSpan (1+y.1*t,y.2)
def stretch (y : Plane) (t : ℝ) := Real.exp (turn y t)
def clockRate (y : Plane) (t : ℝ) := stretch y t + y.2

variable {y : Plane} (h : Region y) {t : ℝ}

theorem region {v : Params} (h : Corner v) : Region (params v) :=
  ⟨div_nonneg (sub_nonneg.mpr h.order) h.pos.le,h.small⟩

namespace Region
include h

theorem allowed : -(1/2:ℝ) < y.2 := (abs_lt.mp h.small).1

theorem sufficient (ht : 0 ≤ t) : 1 ≤ 1+y.1*t := le_add_of_nonneg_right (mul_nonneg h.sign ht)

theorem solved (ht : 0 ≤ t) : turn y t ∈ branch ∧ advance y.2 (turn y t) = 1+y.1*t :=
  Additive.solved h.allowed (h.sufficient ht)

theorem positive (ht : 0 ≤ t) : 0 < clockRate y t := velocity_pos h.allowed (h.solved ht).1

theorem analytic (ht : 0 ≤ t) : AnalyticAt ℝ (fun u : Plane × ℝ => turn u.1 u.2) (y,t) :=
  (analytic_logSpan (v := (1+y.1*t,y.2)) h.allowed (h.sufficient ht)).comp_of_eq
    ((analyticAt_const.add ((analyticAt_fst.comp analyticAt_fst).mul analyticAt_snd)).prod
     (analyticAt_snd.comp analyticAt_fst)) rfl

theorem deriv (ht : 0 ≤ t) : HasDerivAt (turn y) (y.1/clockRate y t) t := by
  refine ((inverse_rate h.allowed (h.sufficient ht)).comp t
    (((hasDerivAt_id' t).const_mul y.1).const_add 1)).congr_deriv ?_
  simp only [clockRate,stretch,turn,div_eq_mul_inv,mul_one,mul_comm]

theorem zero : turn y 0 = 0 := agrees h.allowed zero_mem (by simp [advance])

theorem mono : MonotoneOn (turn y) (Ici 0) := by
  intro a ha b hb hab
  refine ((advance_mono h.allowed).le_iff_le (h.solved ha).1 (h.solved hb).1).mp ?_
  rw [(h.solved ha).2,(h.solved hb).2]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hab h.sign) 1

theorem nonneg (ht : 0 ≤ t) : 0 ≤ turn y t := h.zero ▸ h.mono (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht ht

theorem one_le (ht : 0 ≤ t) : 1 ≤ stretch y t := Real.one_le_exp (h.nonneg ht)

end Region

theorem total {v : Params} (hv : Corner v) : turn (params v) 1 = span v := by
  unfold turn params length span
  rw [mul_one,sub_div,div_self hv.pos.ne']
  congr 2
  ring

end Hilbert16.Interior.Links.Action
