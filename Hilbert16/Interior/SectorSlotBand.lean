module

public import Hilbert16.Interior.SectorSlots

@[expose] public section

/-! # The effective arguments stay strictly inside their discs -/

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

variable {G} (h : G.Flight a) (ht : D.t=0 → 2 < D.u) (hs : 0 < s) (hs' : s ≤ 1)
namespace Flight
include h

theorem position_large : Tendsto (fun w => ‖G.position w‖) a atTop := by
  have hv := h.exit.norm
  rw [Complex.norm_real,Real.norm_of_nonneg D.large.le] at hv
  refine tendsto_atTop_mono' _ ?_ (h.modulus.const_mul_atTop (half_pos D.large))
  filter_upwards [h.plane,hv.eventually_const_le (half_lt_self D.large)] with w hw hv
  rwa [Gauge.exit,norm_div,le_div_iff₀ (norm_pos_iff.mpr hw.hi_ne)] at hv

theorem inner_large (he : D.t≠0) : Tendsto (fun w => ‖G.q w‖) a atTop :=
  tendsto_atTop.mpr fun b => (h.far (b:=b) fun hh => (he hh).elim).mono fun _ hx => hx.le

include ht hs hs' in
theorem slots : ∀ᶠ w in a, G.values s w ∈ (cube D).within := by
  refine eventually_all.mpr fun i => ?_
  cases i
  · filter_upwards [h.near] with w hw
    rw [mem_ball,dist_eq_norm]
    exact hw.trans_le (show D.u/2000 ≤ D.u/20 by linarith [D.small])
  · exact h.exit.eventually (ball_mem_nhds _ ((cube D).pos .upper))
  · exact (h.slow hs).eventually (ball_mem_nhds _ one_pos)
  · exact (h.unit_bound hs.le hs').mono fun _ hx => mem_ball_zero_iff.mpr hx
  · exact (h.stretch _).eventually (ball_mem_nhds _ ((cube D).pos .stretch))
  · exact (h.drift hs).eventually (ball_mem_nhds _ one_pos)
  · filter_upwards [h.far (b:=1) (by simpa using ht)] with w hw
    exact mem_ball_zero_iff.mpr (show ‖(G.q w)⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw)
  filter_upwards [h.position_large.eventually_gt_atTop 1] with w hw
  exact mem_ball_zero_iff.mpr (show ‖(G.position w)⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw)

end Flight
variable (G) [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]

def fill (hb : D.Book P s) : (cube D).Fill P G.air r.isLt.le where
  E := G.values s
  e := G.centres s
  track := G.values_track hb hs
  maps := G.centres_mem ht hs hs'
  mem := ((G.flight.plane).mono fun _ hw => hw.ord).and (G.flight.slots ht hs hs')

end Gauge
end Canvas
end Hilbert16.Flags.Layout
