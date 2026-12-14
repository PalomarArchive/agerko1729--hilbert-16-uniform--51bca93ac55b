module

public import Hilbert16.Interior.SectorAir

@[expose] public section

/-! # Admissibility of the physical contour throughout the upper band -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {G} (h : G.Flight a)
include h
namespace Flight

theorem far (hb : D.t=0 → 2*b < D.u) : ∀ᶠ w in a,b < ‖G.q w‖ := by
  have hf : ∀ᶠ w in a,b < (D.u/2)*‖D.clock w‖ := by
    by_cases he : D.t=0
    · exact .of_forall fun w => by simp [Pivots.clock,he]; linarith [hb he]
    exact ((h.size he).const_mul_atTop (half_pos D.small)).eventually_gt_atTop b
  filter_upwards [hf,h.near,h.plane] with w hf he hw
  have hu := norm_sub_norm_le (D.u:ℂ) (G.inner w)
  rw [Complex.norm_real,Real.norm_of_nonneg D.small.le,norm_sub_rev] at hu
  have hv : D.u/2 ≤ ‖G.inner w‖ := by linarith [D.small]
  rw [inner,norm_div,le_div_iff₀ (norm_pos_iff.mpr hw.lo_ne)] at hv
  exact hf.trans_le hv

theorem admissible (hc : 0 < C) (hb : D.t=0 → 2 < D.u) :
    ∀ᶠ w in a,Contour.Admissible (Tree.sign w) C (G.site w) := by
  have hl := Contour.aligned D.large h.upper (h.plane.mono fun _ hw => hw.signR) (h.plane.mono fun _ hw => hw.high)
  have hq : ∀ᶠ w in a,-(G.q w).re/250 < Contour.im (Tree.sign w) (G.q w) := by
    filter_upwards [h.near,h.plane] with w he hw
    let z := (D.u:ℂ)*D.clock w
    have hm : 0 ≤ Contour.im (Tree.sign w) z := by
      rw [show z = _*_ from rfl,Contour.im_mul]; exact mul_nonneg D.small.le hw.signL
    refine Contour.direction_of_near hw.low hm ?_
    have hv := mul_le_mul_of_nonneg_right he.le (norm_nonneg (D.clock w))
    rw [← norm_mul,sub_mul,inner,div_mul_cancel₀ _ hw.lo_ne] at hv
    rw [show ‖z‖ = D.u*‖D.clock w‖ by simp [z,abs_of_pos D.small]]
    linarith [mul_nonneg D.small.le (norm_nonneg (D.clock w))]
  have he := h.far (b:=1) (by simpa using hb)
  exact Contour.domain hc h.domain ((h.plane.mono fun _ hw => hw.low).and (hq.and he)) hl h.ratio
    (h.plane.mono fun w hw => G.small _ hw.ord)

theorem modulus : Tendsto (fun w : Point n Y => ‖w.1 r‖) a atTop := by
  have hi := h.upper.norm
  rw [Complex.norm_real,Real.norm_of_nonneg D.large.le] at hi
  refine tendsto_atTop_mono' _ ?_ (h.domain.large.atTop_div_const (mul_pos zero_lt_two D.large))
  filter_upwards [hi.eventually_le_const (show D.v < 2*D.v by linarith [D.large]),h.plane] with w hw hh
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hh.hi_ne)] at hw
  rw [div_le_iff₀ (mul_pos zero_lt_two D.large)]
  linarith

theorem gate : Tendsto (fun w : Point n Y => D.v*‖w.1 r‖) a atTop := h.modulus.const_mul_atTop D.large

theorem bounds : ∀ᶠ w in a, D.v*‖w.1 r‖ ≤ 2*‖G.Q w‖ ∧ ‖G.Q w‖ ≤ 2*(D.v*‖w.1 r‖) := by
  have hi := h.outer.norm
  rw [Complex.norm_real,Real.norm_of_nonneg D.large.le] at hi
  filter_upwards [hi.eventually_le_const (show D.v < 2*D.v by linarith [D.large]),
    hi.eventually_const_le (half_lt_self D.large),h.plane] with w hu hl hw
  rw [Gauge.outer,norm_div,div_le_iff₀ (norm_pos_iff.mpr hw.hi_ne)] at hu
  rw [Gauge.outer,norm_div,le_div_iff₀ (norm_pos_iff.mpr hw.hi_ne)] at hl
  constructor <;> linarith

end Flight
end Gauge
end Canvas
end Hilbert16.Flags.Layout
