module

public import Hilbert16.Interior.ContourPower
public import Hilbert16.Interior.ContourCost

@[expose] public section

/-! # Uniform integrated cost of each slow profile on any ordered segment -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def chargeG (v : Site) (p : Segment) (t : ℂ) := p.2.1 / denom (q v) (δ v) (clock v p t)
def slowPrice (r : ℝ) := 8 * Real.exp (3*r)/r
def speed (e : Bool) (v : Site) (p : Segment) (t : ℝ) := gauge e p.2.1 / progress e v p t

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {t r : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include h ht

theorem speed_bound : ‖chargeG v p t‖ ≤ 8 * Contour.speed e v p t := by
  have hu := h.node ht
  have hd : 0 < ‖denom (q v) (δ v) (clock v p t)‖ := norm_pos_iff.mpr hu.nonzero
  have hv := h.progressing ht
  have hz := Wedge.upper e (clock v p t)
  rw [← progress_eq] at hz
  have hp : ‖p.2.1‖ ≤ 2*gauge e p.2.1 := by linarith [h.speed.lower,norm_nonneg p.2.1]
  have he : progress e v p t ≤ 4*‖denom (q v) (δ v) (clock v p t)‖ := by linarith [hu.lower]
  rw [chargeG,norm_div,Contour.speed,← mul_div_assoc,div_le_div_iff₀ hd hv.1]
  linarith [mul_le_mul hp he hv.1.le ((norm_nonneg _).trans hp)]

theorem deriv_model (left : Bool) (r : ℝ) :
    HasDerivAt (model e v p left r) (Interior.rate left r*(Contour.speed e v p t*model e v p left r t)) t := by
  have hu : HasDerivAt (progress e v p) (gauge e p.2.1) t :=
    (((hasDerivAt_id' t).mul_const _).const_add _).congr_deriv (one_mul _)
  have hd := ((hu.log (h.progressing ht).1.ne').sub_const (Real.log (gauge e (anchor v left)))).const_mul (Interior.rate left r)
  refine hd.exp.congr_deriv ?_
  unfold Contour.speed model
  ring

omit ht in
theorem mass (left : Bool) (hr : 0 < r) :
    Cost (fun t => r*(Contour.speed e v p t*model e v p left r t)) 1 := by
  let u := model e v p left r
  let m := fun t => r*(Contour.speed e v p t*u t)
  refine ⟨fun t => if left then 1-u t else u t,m,fun t ht => ?_,fun t ht => ?_⟩
  · have hv : ContinuousAt (progress e v p) t := by unfold progress; fun_prop
    exact (continuousAt_const.mul ((continuousAt_const.div hv (h.progressing ht).1.ne').mul
      (h.deriv_model ht left r).continuousAt)).continuousWithinAt
  have hd := h.deriv_model ht left r
  have hi := h.model_bound ht left hr.le
  have hl : 0 ≤ u t := (Real.exp_pos _).le
  cases left
  · exact ⟨hd,le_rfl,hl,hi⟩
  exact ⟨(hd.const_sub 1).congr_deriv (by simp [m,u,Interior.rate]),le_rfl,sub_nonneg.mpr hi,sub_le_self _ hl⟩

omit ht in
theorem slow_cost (left : Bool) (hr : 0 < r) :
    Cost (fun t => ‖chargeG v p t‖*‖power v left (Interior.rate left r) (clock v p t)‖) (slowPrice r) := by
  have hp : 0 < slowPrice r := by unfold slowPrice; positivity
  refine ((h.mass left hr).scale hp.le).mono (mul_one _).le fun t ht => ?_
  have hh := h.speed_bound ht
  refine (mul_le_mul hh (h.slow_bound ht left hr.le) (norm_nonneg _) ((norm_nonneg _).trans hh)).trans_eq ?_
  unfold slowPrice
  field_simp

end Route
end Hilbert16.Interior.Contour

