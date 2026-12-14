module

public import Hilbert16.Interior.SectorTrace

@[expose] public section

/-! # Coefficients of a logarithmic inverse on the circle -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Sector LogCircle
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}


variable {P} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {F H : Point n Y → ℕ → ℂ → ℂ} {R S : Y → ℕ → ℂ → ℂ}
    {z d : Point n Y → ℂ} {u v : Y → ℂ}

theorem Track.integrand (h₁ : ∀ j,P.Track a (fun w => F w j (z w)) hq (fun y => R y j (u y)))
    (h₂ : ∀ j,P.Track a (fun w => H w j (d w)) hq (fun y => S y j (v y)))
    (hz : P.Track a z hq u) (hl : ∀ y∈J,u y∈rim)
    (hc : ∀ y∈J,‖Series.diff (R y) (S y) (v y) (u y) 0 - u y‖ ≤ 1/4) (j : ℕ) :
    P.Track a (fun w => Series.integrand (F w) (H w) (d w) j (z w)) hq
      (fun y => Series.integrand (R y) (S y) (v y) j (u y)) := by
  have hv (i : ℕ) : P.Track a (fun w => Series.diff (F w) (H w) (d w) (z w) i) hq
      (fun y => Series.diff (R y) (S y) (v y) (u y) i) := (h₁ i).sub (h₂ i)
  by_cases he : j=0
  · simp only [Series.integrand,he,↓reduceIte]
    exact Track.trace hz hl (hv 0) hc
  simp only [Series.integrand,he,↓reduceIte]
  exact Track.log_series (V:=fun w => Series.ratio (F w) (H w) (d w) (z w))
    (g:=fun y => Series.ratio (R y) (S y) (v y) (u y))
    (fun i => (hv i).div (hv 0) (fun _ h => near_nonzero (hl _ h) (hc _ h))) j

lemma near_difference {z d V W : ℂ} (ha : ‖d‖ ≤ 1/8) (hv : ‖V-z‖ ≤ 1/50) (hw : ‖W-d‖ ≤ 1/50) :
    ‖V-W-z‖ ≤ 1/4 := by
  rw [show V-W-z = (V-z)-W by ring]
  linarith [norm_sub_le (V-z) W,norm_sub_norm_le W d]

end Canvas
end Hilbert16.Flags.Layout
