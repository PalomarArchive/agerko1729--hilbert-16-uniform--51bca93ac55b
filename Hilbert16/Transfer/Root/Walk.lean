module

public import Hilbert16.Interior.ContourArrow
public import Hilbert16.Interior.ContourRestricted
public import Hilbert16.Interior.ContourTransfer
public import Hilbert16.Transfer.Root.Source

@[expose] public section

/-! Oriented legs of the additive contour in physical coordinates. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

lemma side_cast (up : Bool) (t : ℝ) : side up t = (↑(Interior.side up t):ℂ) := side_real up t

def home (v : Site) (out : Bool) := if out then loc (q v) (δ v) (Q v) else q v
def walk (C : ℝ) (v : Site) (up : Bool) (i : Leg) (t : ℝ) := position v (piece C v i) (side up t)
def pulse (C : ℝ) (v : Site) (up : Bool) (i : Leg) (t : ℝ) := sign up (chargeG v (piece C v i) (side up t))

namespace Admissible
include h

lemma reaches : ‖q v‖+‖L v‖ ≤ 3*‖Q v‖ :=
  h.q_wedge.sum ⟨h.length_pos.le,by linarith [h.length_pos,h.direction]⟩
lemma total_pos : 0 < ‖Q v‖ := by linarith [h.reaches,h.inner,h.span]
lemma end_node : Node (q v) (δ v) (Q v) :=
  ⟨.inl h.start,.inl (add_pos h.start h.length_pos),by linarith [h.reaches,h.total_pos,norm_nonneg (L v)],h.small.le⟩

lemma start_eq : loc (q v) (δ v) (q v) = q v := by
  have hb : Node (q v) (δ v) (q v) := ⟨.inl h.start,.inl h.start,by linarith [h.inner],h.small.le⟩
  rw [loc,offset,principal.inner hb.valid (by simp [input,diff]),Complex.exp_zero,mul_one]

theorem itinerary (up : Bool) :
    walk C v up (initial up) 0 = home v (!up) ∧
    walk C v up (initial up) 1 = walk C v up .middle 0 ∧
    walk C v up .middle 1 = walk C v up (initial (!up)) 0 ∧
    walk C v up (initial (!up)) 1 = home v up := by
  have hv : pivot C v + strip C v + pivot C v = L v := by unfold strip; ring
  cases up <;> simp [walk,home,initial,position,clock,distTo,piece,side,h.start_eq,hv,Q]

variable (up : Bool) (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ht

lemma walk_range (hb : 8*(max 1 d)<‖q v‖) :
    walk C v up i t ∈ (Transfer.Sector.half e d).region ∧
      ‖q v‖ ≤ 4*‖walk C v up i t‖ ∧ ‖walk C v up i t‖ ≤ 4*‖Q v‖ := by
  have hh := Links.Action.side_time up ht
  rw [walk,side_cast]
  have hv := (h.along i).lateral hh
  exact ⟨(h.along i).sector hh hb,by linarith [hv.2.2.1],hv.2.2.2⟩

lemma pulse_le : ‖pulse C v up i t‖ ≤ 40*‖Q v‖ := by
  have hk : ∀ x, ‖sign up x‖=‖x‖ := by intro x; cases up <;> simp [sign]
  rw [pulse,hk,side_cast,chargeG,norm_div]
  have hs := Links.Action.side_time up ht
  have hn := (h.along i).node hs
  have hu : 1/6 ≤ ‖denom (q v) (δ v) (clock v (piece C v i) (↑(Interior.side up t)))‖ := by
    linarith [h.inner,(h.along i).far hs,hn.lower]
  rw [div_le_iff₀ (norm_pos_iff.mpr hn.nonzero)]
  linarith [h.speed_bound i,h.reaches,h.inner,h.total_pos,mul_le_mul_of_nonneg_left hu h.total_pos.le]

lemma pulse_eq : pulse C v up i t*(walk C v up i t+δ v*q v) = sign up (piece C v i).2.1 := by
  have hu := ((h.along i).node (Links.Action.side_time up ht)).nonzero
  unfold pulse walk
  rw [side_cast,chargeG]
  change sign up (_/denom _ _ _) * denom _ _ _ = _
  have hk (x y) : sign up x*y=sign up (x*y) := by cases up <;> simp [sign]
  rw [hk,div_mul_cancel₀ _ hu]

lemma walk_deriv : HasDerivAt (walk C v up i) (pulse C v up i t*walk C v up i t) t := by
  refine ((h.along i).derivatives up ht).1.congr_deriv ?_
  unfold pulse walk chargeH chargeG
  cases up <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> ring

end Admissible
end Hilbert16.Interior.Contour
