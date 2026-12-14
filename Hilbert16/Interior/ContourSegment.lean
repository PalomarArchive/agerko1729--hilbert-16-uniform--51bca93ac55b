module

public import Hilbert16.Interior.ContourSector

@[expose] public section

/-! # Segments ordered in physical action, including their distances to both ends -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

abbrev Site := ℂ × ℂ × ℂ
def q (v : Site) := v.1
def L (v : Site) := v.2.1
def δ (v : Site) := v.2.2
def Q (v : Site) := q v+L v
def side (up : Bool) (t : ℂ) := if up then t else 1-t
def sign (up : Bool) (t : ℂ) := if up then t else -t

abbrev Segment := ℂ × ℂ × ℂ
def distTo (p : Segment) (left : Bool) (t : ℂ) :=
  (if left then p.1 else p.2.2) + side left t*p.2.1
def clock (v : Site) (p : Segment) (t : ℂ) := q v + distTo p true t
def anchor (v : Site) (left : Bool) := if left then q v else Q v
def height (v : Site) (z : ℂ) (left : Bool) := diff (anchor v left) z + offset (q v) (δ v) z
def position (v : Site) (p : Segment) (t : ℂ) := loc (q v) (δ v) (clock v p t)

structure Route (e : Bool) (v : Site) (p : Segment) : Prop where
  inner : Wedge e (q v)
  pos : 0 < (q v).re
  small : ‖δ v‖ ≤ width
  start : Wedge e p.1
  speed : Wedge e p.2.1
  stop : Wedge e p.2.2
  length : p.1+p.2.1+p.2.2 = L v

theorem side_real (up) (t : ℝ) : side up (↑t) = (↑(if up then t else 1-t):ℂ) := by cases up <;> simp [side]

namespace Route
variable {e : Bool} {v : Site} {p : Segment} (h : Route e v p)
include h

theorem split (t : ℂ) : distTo p true t + distTo p false t = L v := by
  rw [← h.length]
  simp only [distTo,side,Bool.false_eq_true,↓reduceIte]
  ring

theorem end_eq (t : ℂ) : clock v p t + distTo p false t = Q v := by
  unfold Q clock
  rw [add_assoc,h.split]

theorem gauge_order : gauge e (q v) ≤ gauge e (Q v) := by
  unfold Q
  rw [gauge_add,← h.length]
  linarith [((h.start.add h.speed).add h.stop).lower,norm_nonneg (p.1+p.2.1+p.2.2)]

theorem outer : Wedge e (Q v) ∧ 0 < (Q v).re := by
  have hk : Wedge e (L v) := h.length ▸ (h.start.add h.speed).add h.stop
  exact ⟨h.inner.add hk,add_pos_of_pos_of_nonneg h.pos hk.re⟩

theorem atAnchor (left : Bool) : Wedge e (anchor v left) ∧ 0 < (anchor v left).re := by
  cases left
  · exact h.outer
  exact ⟨h.inner,h.pos⟩

variable {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ht

theorem between (left : Bool) : Wedge e (distTo p left t) := by
  rw [distTo,side_real]
  cases left
  · exact h.stop.add (h.speed.scale (sub_nonneg.mpr ht.2))
  exact h.start.add (h.speed.scale ht.1)

theorem zone : Wedge e (clock v p t) ∧ 0 < (clock v p t).re :=
  ⟨h.inner.add (h.between ht true),add_pos_of_pos_of_nonneg h.pos (h.between ht true).re⟩

theorem far : ‖q v‖ ≤ 3*‖clock v p t‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.inner.sum (h.between ht true))

theorem far' : ‖q v‖ < 10*‖clock v p t‖ := by
  have he := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (.inl (h.zone ht).2))
  linarith [h.far ht]

theorem close : ‖clock v p t‖ ≤ 3*‖Q v‖ := by
  rw [← h.end_eq t]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans ((h.zone ht).1.sum (h.between ht false))

theorem node : Node (q v) (δ v) (clock v p t) :=
  ⟨.inl h.pos,.inl (h.zone ht).2,(h.far' ht).le,h.small⟩

theorem lateral : -‖position v p t‖/10 ≤ (position v p t).re ∧ -‖position v p t‖/10 ≤ im e (position v p t) ∧
    ‖q v‖/4 ≤ ‖position v p t‖ ∧ ‖position v p t‖ ≤ 4*‖Q v‖ := by
  obtain ⟨hr,hi⟩ := (h.zone ht).1.physical (h.node ht)
  refine ⟨hr,hi,?_⟩
  unfold position
  obtain ⟨ha,hb⟩ := (h.node ht).bounds
  constructor <;> linarith [h.far ht,h.close ht,norm_nonneg (clock v p t)]

end Route
end Hilbert16.Interior.Contour

