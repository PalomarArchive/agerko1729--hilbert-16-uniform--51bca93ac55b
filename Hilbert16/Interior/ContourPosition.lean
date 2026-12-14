module

public import Hilbert16.Interior.ContourMarks
public import Hilbert16.Interior.ContourArrow

@[expose] public section

/-! # Recovery of real positions and logarithmic heights from the contour -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Links

theorem outer_real (v : Additive.Params) : Q (realSite v) = ↑(Additive.corrected v) := by
  unfold Q q L realSite Action.length
  push_cast
  ring

variable {C : ℝ} {v : Additive.Params} {e : Bool} (h : Admissible e C (realSite v))
include h
namespace Admissible

theorem small_real : |Additive.delta v| ≤ Contour.width := by
  simpa only [δ,realSite,Complex.norm_real,Real.norm_eq_abs] using h.small.le

theorem strict_real : Action.Strict v := by
  have hl : Additive.lower v < Additive.corrected v := sub_pos.mp h.length_real
  have hd := h.small_real
  unfold Contour.width at hd
  exact ⟨⟨h.start,hl.le,by linarith [principal.small]⟩,hl⟩

theorem anchor_real (left : Bool) :
    Complex.log (q (realSite v)) - Complex.log (anchor (realSite v) left) =
      -(↑(Action.height (Action.params v) left):ℂ) := by
  have hk := h.strict_real
  cases left
  · change Complex.log (↑(Additive.lower v)) - Complex.log (Q (realSite v)) =
      -(↑(Real.log (1 + (Action.params v).1)):ℂ)
    rw [outer_real,hk.sum_eq,Real.log_div (hk.pos.trans hk.lt).ne' hk.pos.ne',
      Complex.ofReal_sub,Complex.ofReal_log hk.pos.le,Complex.ofReal_log (hk.pos.trans hk.lt).le]
    ring
  simp [anchor,Action.height]

variable (up : Bool) (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ht
local notation "τ" => Interior.side up (mark (fraction C v) up i t)
local notation "p" => piece C (realSite v) i
local notation "z" => clock (realSite v) p (side up (Complex.ofReal t))
local notation "y" => Action.params v

theorem native_time : τ ∈ Icc (0:ℝ) 1 :=
  Action.side_time up (range_mark h.fraction_real.1 h.fraction_real.2 up i ht)

theorem turn_real : turn (q (realSite v)) (δ (realSite v)) z = ↑(Action.turn y τ) := by
  rw [h.clock_real]
  exact Contour.clock_real v h.strict_real.toCorner h.small_real (h.native_time up i ht).1

theorem height_real (left : Bool) : height (realSite v) z left = ↑(Action.turn y τ - Action.height y left) := by
  rw [height_turn,h.turn_real up i ht,h.anchor_real,Complex.ofReal_sub,sub_eq_add_neg]

theorem loc_real : loc (q (realSite v)) (δ (realSite v)) z = ↑(Action.atTime v τ) := by
  have he := ((h.along i).node (Action.side_time up ht)).position
  rw [show (↑(Interior.side up t):ℂ) = side up t from (side_real up t).symm] at he
  rw [he,h.turn_real up i ht,Action.atTime,Action.stretch,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

theorem denom_real : denom (q (realSite v)) (δ (realSite v)) z = ↑(Additive.lower v * Action.clockRate y τ) := by
  rw [denom,h.loc_real up i ht,Action.atTime,Action.clockRate]
  change _ + (↑(Additive.delta v):ℂ)*↑(Additive.lower v) = _
  push_cast
  change _ = (↑(Additive.lower v):ℂ)*(_+↑(Additive.delta v))
  ring

theorem power_real (left : Bool) (b : ℝ) : power (realSite v) left b z = ↑(Action.power left b y τ) := by
  rw [power,h.height_real up i ht,Action.power,Complex.ofReal_exp,Complex.ofReal_mul]

end Admissible
end Hilbert16.Interior.Contour
