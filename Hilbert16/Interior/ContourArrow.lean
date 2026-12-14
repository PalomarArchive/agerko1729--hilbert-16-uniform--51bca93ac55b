module

public import Hilbert16.Interior.ContourLayer
public import Hilbert16.Interior.ContourSlow
public import Hilbert16.Interior.ContourLateral
public import Hilbert16.Transfer.ODE.Line

@[expose] public section

/-! # Change of variables on the oriented contour -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

theorem height_turn (v z left) :
    height v z left = turn (q v) (δ v) z + (Complex.log (q v)-Complex.log (anchor v left)) := by
  unfold height turn diff
  ring

theorem clock_deriv (v p up) (t : ℝ) :
    HasDerivAt (fun u : ℝ => clock v p (side up u)) (sign up p.2.1) t := by
  have he : HasDerivAt (fun u : ℝ => side up u) (sign up 1) t := by
    cases up
    · exact (Transfer.ODE.ofReal_deriv t).const_sub 1
    exact Transfer.ODE.ofReal_deriv t
  exact (((he.mul_const _).const_add _).const_add _).congr_deriv (by cases up <;> simp [sign])

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p) (up : Bool) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
include h ht

theorem derivatives :
    HasDerivAt (fun u : ℝ => position v p (side up u)) (sign up (chargeH v p (side up t))) t ∧
    ∀ left, HasDerivAt (fun u : ℝ => Contour.height v (clock v p (side up u)) left)
      (sign up (chargeG v p (side up t))) t := by
  have hs := Links.Action.side_time up ht
  have hd := (h.node hs).derivatives (h.far' hs)
  rw [show (↑(Interior.side up t):ℂ) = side up t from (side_real up t).symm] at hd
  have he := clock_deriv v p up t
  refine ⟨(hd.2.comp_of_eq t he rfl).congr_deriv ?_,fun left => ?_⟩
  · unfold chargeH position
    cases up <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> ring
  simp_rw [height_turn]
  refine ((hd.1.comp_of_eq t he rfl).add_const _).congr_deriv ?_
  unfold chargeG
  cases up <;> simp only [sign,Bool.false_eq_true,↓reduceIte,div_eq_mul_inv] <;> ring

end Route
end Hilbert16.Interior.Contour

