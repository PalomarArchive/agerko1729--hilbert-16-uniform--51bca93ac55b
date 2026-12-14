module

public import Hilbert16.Interior.ContourSegment
public import Hilbert16.Transfer.Sector.Rows

@[expose] public section

/-! # Compatibility of the contour and the sectorial coefficient domains -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

theorem project (e b z) : (Transfer.Sector.half e b).R z = gauge e z := by
  cases e <;> simp [Transfer.Sector.half,Transfer.Sector.Plane.R,gauge,im]

theorem enter {e : Bool} {b : ℝ} {w : ℂ} (hb : 2*(max 1 b) < ‖w‖)
    (hr : -‖w‖/10 ≤ w.re) (hi : -‖w‖/10 ≤ im e w) :
    w ∈ (Transfer.Sector.half e b).region := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [← abs_im e] at hn
  have hp : ∀ z : ℝ, -‖w‖/10 ≤ z → |z| ≤ z+‖w‖/5 := by
    intro z hz
    rw [abs_le]; constructor <;> linarith [norm_nonneg w]
  change max 1 b < (Transfer.Sector.half e b).R w ∧ _
  rw [project]
  unfold gauge
  constructor <;> linarith [hp _ hr,hp _ hi,le_max_left 1 b]

theorem Route.sector {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : 8*(max 1 b) < ‖q v‖) : position v p t ∈ (Transfer.Sector.half e b).region := by
  obtain ⟨hr,hi,hl,_⟩ := h.lateral ht
  exact enter (by linarith) hr hi

theorem Node.logarithm {q δ z : ℂ} (h : Node q δ z) (hz : 0 ≤ z.re) :
    Complex.log (loc q δ z) = Complex.log z + offset q δ z := by
  have he : loc q δ z = Complex.exp (Complex.log z+offset q δ z) := by
    rw [Complex.exp_add,Complex.exp_log h.z_ne]; rfl
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hb := abs_le.mp ((Complex.abs_im_le_norm _).trans h.near.1)
  rw [he]
  apply Complex.log_exp <;> rw [Complex.add_im,Complex.log_im] <;> linarith [Real.two_le_pi]

theorem Route.height {e : Bool} {v : Site} {p : Segment} (h : Route e v p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (left : Bool) :
    Contour.height v (clock v p t) left = Complex.log (position v p t) - Complex.log (anchor v left) := by
  rw [position,(h.node ht).logarithm (h.zone ht).2.le]
  unfold Contour.height diff
  ring

end Hilbert16.Interior.Contour

