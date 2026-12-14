module

public import Hilbert16.Interior.SectorSigns
public import Hilbert16.Interior.SectorRing

@[expose] public section

/-! # Bounded analytic flag coefficients of the simple-root transfer -/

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

open Sector.Root
variable {U : Mesh (Fin j)} {φ : Contour.Phase X (Contour.Amps j) → ℂ} (F : Source U x φ)
    [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hb : D.Book P U.s) (ht : D.t=0 → 4 < D.u)
    (ha : AnalyticOnNhd ℂ ξ J) (hm : MapsTo (G.base ξ) J F.J)
    (hz : AnalyticOnNhd ℂ z J) (hs : ∀ y∈J,‖z y‖ < 2)

include hb ht ha hm

include hz hs in
theorem pie_track [CompleteSpace X] (out e : Bool) (k : Role) :
    P.Track (G.signed e) (fun w => Contour.mpie F e (κ D w) (G.input ξ w) out k (z w.2))
      r.isLt.le (fun y => Contour.cpie F e (G.optional y) (G.base ξ y) out k (z y)) := by
  let H := F.scene.rows k out
  have hv := G.reading H (by simpa using ht) U.pos U.small (open_box F.scene.openJ) hb
    (dataG_hol out (G.base_hol ha) hz) (dataG_mem out hm hs) out e (Nat.cast_nonneg k.offset)
  have hc y : G.origin H (dataG out (G.base ξ) z) out e y = Contour.cpie F e (G.optional y) (G.base ξ y) out k (z y) := by
    rw [G.origin_eq,G.centreG]; rfl
  refine ((hv.mono (G.signed_le e)).same hc).congr ?_
  filter_upwards [G.flight.plane.filter_mono (G.signed_le e),G.flight.node.filter_mono (G.signed_le e),G.point_sign e]
    with w hw hn he
  rw [G.read_eq,G.argsG _ _ out _ hw hn,he]
  rfl

theorem bias_track [CompleteSpace X] (out e : Bool) :
    P.Track (G.signed e) (fun w => Contour.mbias F e (κ D w) (G.input ξ w) out)
      r.isLt.le (fun y => Contour.cbias F e (G.optional y) (G.base ξ y) out) := by
  have hv := G.pie_track F hb ht ha hm (z:=fun _ => 0) (fun _ _ => analyticAt_const) (by simp)
  have hf := hv out e .integral
  cases out
  · refine hf.congr (.of_forall fun w => ?_)
    simp [Contour.mbias,Contour.diff,Contour.home]
  have he := (hv false e .log).mul ((G.drift_track hb U.pos).mono (G.signed_le e))
  have hh := hf.add he
  rw [mul_zero,add_zero] at hh
  refine hh.congr (.of_forall fun w => ?_)
  simp only [Contour.mbias,Pi.mul_apply,Pi.add_apply,drift,← G.slow_eq]
  rfl

include hz in
theorem load_track [CompleteSpace X] (hs : ∀ y∈J,‖z y/(F.D.r:ℂ)‖ < 2) (up e : Bool) :
    P.Track (G.signed e) (fun w => Contour.mloadG F up e (κ D w) (G.input ξ w) (z w.2))
      r.isLt.le (fun y => Contour.cloadG F up e (G.optional y) (G.base ξ y) (z y)) := by
  have hh := G.bias_track F hb ht ha hm
  have hk := ((hh up e).sub (hh (!up) e)).cexp
  have hZ : AnalyticOnNhd ℂ (fun y => z y/(F.D.r:ℂ)) J := fun _ hy => (hz _ hy).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  exact hk.mul (G.pie_track F hb ht ha hm hZ hs (!up) e .value)

end Gauge
end Canvas
end Hilbert16.Flags.Layout
