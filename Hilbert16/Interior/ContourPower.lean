module

public import Hilbert16.Interior.ContourSegment
public import Hilbert16.Interior.LinkActionLayers

@[expose] public section

/-! # Comparing lifted powers to powers of a monotone real coordinate -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def power (v : Site) (left : Bool) (b : ℝ) (z : ℂ) :=
  Complex.exp (b*height v z left)
def progress (e : Bool) (v : Site) (p : Segment) (t : ℝ) :=
  gauge e (q v) + gauge e p.1 + t*gauge e p.2.1
def model (e : Bool) (v : Site) (p : Segment) (left : Bool) (r t : ℝ) :=
  Real.exp (Interior.rate left r * (Real.log (progress e v p t) - Real.log (gauge e (anchor v left))))

theorem progress_eq (e v p t) : progress e v p t = gauge e (clock v p t) := by
  simp only [progress,clock,distTo,side,↓reduceIte,gauge_add,gauge_mul,add_assoc]

theorem re_height (v : Site) (left : Bool) (z : ℂ) : (height v z left).re =
    Real.log ‖z‖ - Real.log ‖anchor v left‖ + (offset (q v) (δ v) z).re := by
  simp only [height,diff,Complex.add_re,Complex.sub_re,Complex.log_re]

theorem norm_power (v : Site) (left : Bool) (b : ℝ) (z : ℂ) :
    ‖power v left b z‖ = Real.exp (b*(height v z left).re) := by simp [power,Complex.norm_exp,Complex.mul_re]

theorem log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log x - Real.log y ≤ x/y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

theorem Wedge.positive {z : ℂ} {e : Bool} (h : Wedge e z) (hz : 0 < z.re) : 0 < gauge e z :=
  (mul_pos (by norm_num) (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (.inl hz)))).trans_le h.lower

theorem Wedge.log_diff {z : ℂ} {e : Bool} (h : Wedge e z) (hz : 0 < z.re) :
    |Real.log ‖z‖ - Real.log (gauge e z)| ≤ 1 := by
  have hk := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (.inl hz))
  have hv := h.positive hz
  have h₁ : ‖z‖/gauge e z ≤ 2 := (div_le_iff₀ hv).mpr (by linarith [h.lower])
  have h₂ : gauge e z/‖z‖ ≤ 2 := (div_le_iff₀ hk).mpr (upper _ _)
  rw [abs_le]
  constructor <;> linarith [log_le hv hk,log_le hk hv]

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include h ht

theorem progressing : 0 < progress e v p t ∧ gauge e (q v) ≤ progress e v p t ∧ progress e v p t ≤ gauge e (Q v) := by
  rw [progress_eq]
  refine ⟨(h.zone ht).1.positive (h.zone ht).2,?_,?_⟩
  · rw [clock,gauge_add]
    exact le_add_of_nonneg_right ((mul_nonneg (by norm_num) (norm_nonneg _)).trans (h.between ht true).lower)
  rw [← h.end_eq t,gauge_add]
  exact le_add_of_nonneg_right ((mul_nonneg (by norm_num) (norm_nonneg _)).trans (h.between ht false).lower)

theorem estimate (left : Bool) :
    |(height v (clock v p t) left).re - (Real.log (progress e v p t)-Real.log (gauge e (anchor v left)))| ≤ 3 := by
  rw [re_height,progress_eq,abs_le]
  have ha := abs_le.mp ((h.zone ht).1.log_diff (h.zone ht).2)
  have hb := abs_le.mp ((h.atAnchor left).1.log_diff (h.atAnchor left).2)
  have hc := abs_le.mp ((Complex.abs_re_le_norm _).trans (h.node ht).near.1)
  constructor <;> linarith

theorem model_bound (left : Bool) {r : ℝ} (hr : 0 ≤ r) : model e v p left r t ≤ 1 := by
  rw [model,Real.exp_le_one_iff]
  obtain ⟨ha,hb,hc⟩ := h.progressing ht
  cases left
  · exact mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (Real.log_le_log ha hc))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sub_nonneg.mpr (Real.log_le_log (h.inner.positive h.pos) hb))

theorem slow_bound (left : Bool) {r : ℝ} (hr : 0 ≤ r) :
    ‖power v left (Interior.rate left r) (clock v p t)‖ ≤ Real.exp (3*r) * model e v p left r t := by
  rw [norm_power,model,← Real.exp_add,Real.exp_le_exp]
  have he := abs_le.mp (h.estimate ht left)
  have h₁ := mul_le_mul_of_nonneg_left he.1 hr
  have h₂ := mul_le_mul_of_nonneg_left he.2 hr
  cases left <;> simp only [Interior.rate,Bool.false_eq_true,↓reduceIte] at * <;> linarith

end Route
end Hilbert16.Interior.Contour
