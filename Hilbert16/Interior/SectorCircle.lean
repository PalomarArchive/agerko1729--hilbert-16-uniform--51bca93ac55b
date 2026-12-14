module

public import Hilbert16.Interior.SectorRing

@[expose] public section

/-! # Coefficients of analytic inverse germs by a fixed circle integral -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

open Sector.LogCircle
variable [CompleteSpace Y] {P}
theorem Track.integral (ho : IsOpen J) (hm : ∀ᶠ w in a,w.2∈J) {F : Point n Y → ℂ → ℂ} {G : Y → ℂ → ℂ}
    (hv : (P.over rim).Track (thicken a rim) (fun w => F (Gauge.drop w) w.2.2) hq (uncurry G))
    (hc : ∀ᶠ w in a,ContinuousOn (F w) rim) :
    P.Track a (fun w => Sector.LogCircle.integral (F w)) hq (fun y => Sector.LogCircle.integral (G y)) := by
  have : Nonempty rim := ⟨⟨(1/2),mem_sphere_zero_iff_norm.mpr (by norm_num)⟩⟩
  have : CompactSpace rim := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hr : 0 ≤ (1/2:ℝ) := by norm_num
  let M := RootContour.contour 0 hr
  have he {g : ℂ → ℂ} (hg : ContinuousOn g rim) : -CompactJet.mean M g = Sector.LogCircle.integral g := by
    unfold M; rw [RootContour.mean_eq hr hg]; rfl
  have hb y (hy : y∈J) : ContinuousOn (G y) rim := by
    intro t ht
    have hh := hv.analytic (y,t) ⟨hy,ht⟩
    exact (hh.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).continuousAt.continuousWithinAt
  have hx := (hv.mean M).neg
  have hu : P.Track a (fun w => -CompactJet.mean M (F w)) hq (fun y => -CompactJet.mean M (G y)) := hx
  exact (hu.change_open ho hm (fun _ hy => he (hb _ hy))).congr (hc.mono fun _ ht => he ht)

end Canvas
end Hilbert16.Flags.Layout
