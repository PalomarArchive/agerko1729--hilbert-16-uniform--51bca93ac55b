module

public import Hilbert16.Interior.SectorRun
public import Hilbert16.Interior.SectorCone

@[expose] public section

/-! Simultaneous frozen estimates for both additive transfers above their rate. -/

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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {j k : ℕ}
  {ξ : Y → X × Contour.Amps j} {z : Y → ℂ}

open Contour (Journey Amps Input Phase)
variable (ξ) (z) (F : Journey (Input X j) X (Amps j)) {d : ℝ}

variable {ξ z} [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem transfer_freezing (hJ : IsOpen J) (hC : 0 < C) (hQ : D.t=0 → 2*max 1 b < D.u)
    (hF : Contour.Transfers F C b d x) (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (h : ∀ y∈J,dist (ξ y).1 x < d ∧ ‖(ξ y).2‖ < d ∧ ‖z y‖ < d)
    {M : ℝ} (hb : ∀ A ≥ M,G.Buffered A) (hi : r ≤ i) :
    L.FreezingOn M bg J i (G.endpt (run ξ z F)) := by
  refine FreezingOn.of_halo (G:=G.endpt (run ξ z F)) (fun w _ => ?_) ?_
  · rw [endpt,endpt,G.site_lower hi]
    rfl
  intro β m _ A B U p T ord K hA hu
  refine .of_forall fun e => ⟨|F.radius|,?_⟩
  filter_upwards [G.halo_contour hu (hb A hA) hi e hJ hC hQ,hu.band.halo_open i e hJ hu.subset,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hy hr
  obtain ⟨h₁,h₂,h₃⟩ := h _ hy
  have hs := hF (T.tag v.1) (G.input ξ v.2,z v.2.2) ⟨hv.1,hv.2,h₁,h₂⟩ h₃
  have ha := G.analytic (x:=v.2) (u:=id) hy
    (fun j _ => analyticAt_pi_iff.mp analyticAt_fst j) analyticAt_snd
  exact ⟨hs.hol.comp_of_eq ((pack_hol hξ hz hy).comp_of_eq ha rfl) rfl,
    hs.bound.le.trans (jet_const_cost (le_add_of_nonneg_right hr) _)⟩

end Gauge
end Canvas
end Hilbert16.Flags.Layout
