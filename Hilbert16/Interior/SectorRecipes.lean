module

public import Hilbert16.Interior.SectorArguments

@[expose] public section

/-! # Recovering the physical readouts after substitution -/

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

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z}
    {g : Y → Z} {z : Y → ℂ} {w : Point n Y}

open Sector.Root
lemma ratio_eq (s : ℝ) (q Q : ℂ) : Scene.ratio s q Q = Complex.exp (-(s:ℂ)*Contour.diff q Q) := by
  rw [Scene.ratio,Sector.power,Sector.power,← Complex.exp_sub,Contour.diff]
  congr 1; ring

lemma slow_eq (s : ℝ) (w : Point n Y) : Scene.ratio s (G.q w) (G.Q w) = G.slow s w :=
  ratio_eq _ _ _

lemma stretch_eq {w : Point n Y} (hw : G.Plane w) (hn : Contour.Node (G.q w) (G.delta w.2) (G.Q w)) (s : ℝ) :
    Scene.ratio s (G.position w) (G.Q w) = G.stretch s w := by
  rw [ratio_eq,Contour.diff,position,hn.logarithm hw.big.le,stretch,offset]
  congr 1; ring

variable (out e : Bool)
theorem origin_eq (H : Row J' b s) (B : Y × (Slot → ℂ) → Z) (y : Y) :
    G.origin H B out e y = H.cread out e (G.optional y) (B (y,G.centres s y)) := by
  unfold origin Row.cread optional
  cases out
  · by_cases ht : D.t=0 <;> simp [ht]
  rfl

theorem read_eq (H : Row J' b s) (B : Y × (Slot → ℂ) → Z) (u : ℝ) (w : Point n Y) :
    G.read H B out e u w = H.mread out (D.tag e w) (κ D w) u (Contour.home (G.site w) out)
      (Scene.coord out s (G.q w) (G.Q w)) (B (w.2,G.values s w)) := by
  cases out
  · unfold Scene.coord; rw [G.slow_eq]; rfl
  rfl

variable (g z)
omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma centreG (s : ℝ) (y : Y) : dataG out g z (y,G.centres s y) = (g y,0,1,z y) := by
  cases out <;> rfl

omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma centreH (s : ℝ) (y : Y) : dataH out g z (y,G.centres s y) =
    ((g y,0,1,z y),if out then 0 else ((G.optional y).getD 0)⁻¹,0) := by
  unfold dataH
  rw [G.centreG]
  cases out
  · by_cases ht : D.t=0 <;> simp [centres,optional,atStart,ht]
  rfl

omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma argsG (s : ℝ) (hw : G.Plane w) (hn : Contour.Node (G.q w) (G.delta w.2) (G.Q w)) :
    dataG out g z (w.2,G.values s w) =
      Scene.args out s (g w.2) (G.q w) (G.Q w) (Contour.home (G.site w) out) (z w.2) := by
  unfold Scene.args
  rw [G.slow_eq]
  cases out
  · rfl
  rw [show Contour.home (G.site w) true = G.position w from rfl,G.stretch_eq hw hn]
  rfl

omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma argsH (s : ℝ) (hw : G.Plane w) (hn : Contour.Node (G.q w) (G.delta w.2) (G.Q w)) :
    dataH out g z (w.2,G.values s w) =
      Sector.Annulus.Scene.args out s (g w.2) (G.q w) (G.Q w) (Contour.home (G.site w) out) (z w.2) := by
  unfold Sector.Annulus.Scene.args dataH
  rw [G.argsG g z out s hw hn,G.slow_eq]
  cases out
  · simp [Contour.home,Contour.q,site,Sector.Annulus.Grid.log,values]
  rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
