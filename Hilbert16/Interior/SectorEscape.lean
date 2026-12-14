module

public import Hilbert16.Interior.SectorSigns
public import Hilbert16.Transfer.Matched.Focus

@[expose] public section

/-! # Escape to infinity on the primary zone and exponential thresholds at its edge -/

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

variable {G}

theorem Edge.approach (h : G.Edge a) : Contour.Approach a (speed r) (κ D) G.site (D.v/2) := by
  refine ⟨h.fast,?_,fun t _ => h.width t,half_pos D.large,h.reach⟩
  intro t ht
  filter_upwards [h.growth t ht,G.flight.plane.filter_mono h.ambient] with w hw hu
  exact (Real.log_le_log (norm_pos_iff.mpr hu.Q_ne) (by linarith : ‖G.Q w‖ ≤ 2+‖G.Q w‖)).trans hw

namespace Flight
variable (h : G.Flight a)
include h

lemma depth : Tendsto (fun w => (G.len w).re) a atTop := by
  refine tendsto_atTop_mono' _ ?_ h.domain.cone
  filter_upwards [h.domain.large.eventually_ge_atTop (Real.exp 1),h.plane] with w hw hp
  have hu := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 2 + ‖G.len w‖)
  rw [Real.log_exp] at hu
  exact div_le_self hp.high.le hu

lemma log_slow (t : ℝ) (ht : 0 < t) : ∀ᶠ w in a,Real.log ‖G.Q w‖ ≤ t*(G.len w).re := by
  have hq := h.ratio.norm
  rw [norm_zero] at hq
  filter_upwards [h.domain.cone.eventually_ge_atTop (2/t),hq.eventually_le_const one_pos,h.plane] with w hw hu hp
  rw [norm_div,div_le_one (norm_pos_iff.mpr (right_ne hp.high))] at hu
  have hd : ‖G.Q w‖ ≤ (2 + ‖G.len w‖)^2 := by
    unfold Q; nlinarith [norm_add_le (G.q w) (G.len w),norm_nonneg (G.len w)]
  have ha := Real.log_le_log (norm_pos_iff.mpr hp.Q_ne) hd
  rw [Real.log_pow] at ha
  rw [div_le_div_iff₀ ht (Real.log_pos (by linarith [norm_nonneg (G.len w)]))] at hw
  norm_num at ha
  linarith

theorem escapes : Contour.Escapes a (κ D) G.site := by
  refine ⟨h.depth,h.log_slow,1/2,by norm_num,?_⟩
  filter_upwards [h.plane,h.bounds] with w hw hv
  have hh := (le_abs_self (G.Q w).re).trans (Complex.abs_re_le_norm _)
  change (G.q w).re+(G.len w).re ≤ _ at hh
  change 1/2*(G.len w).re ≤ D.v*‖w.1 r‖
  linarith [hw.low,hv.2]

end Flight
lemma escapes (h : a ≤ G.air) : Contour.Escapes a (κ D) G.site :=
  G.flight.escapes.comp (f:=id) (tendsto_id.mono_left h)

theorem centre_of_signed {F : Contour.Site × Y → ℂ} {g : Bool → Y → ℂ}
    (h : ∀ e a,a ≤ G.signed e → ∀ y∈J,Tendsto Prod.snd a (𝓝 y) → Tendsto (G.endpt F) a (𝓝 (g e y)))
    (he : EqOn (g false) (g true) J) : G.Centre F (g true) := by
  intro a ha y hy hy' v hv
  have hh e : ∀ᶠ w in a, Tree.sign w=e → G.endpt F w∈v := by
    have hv' : v∈𝓝 (g e y) := by cases e; rwa [he hy]; exact hv
    exact eventually_inf_principal.mp
      ((h e _ (inf_le_inf_right _ ha) y hy (hy'.mono_left inf_le_left)).eventually hv')
  exact (eventually_all.mpr hh).mono fun w hw => hw _ rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
