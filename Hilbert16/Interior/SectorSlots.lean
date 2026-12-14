module

public import Hilbert16.Interior.SectorShifts
public import Hilbert16.Interior.SectorUnitBound
public import Hilbert16.Interior.SectorEndpoint

@[expose] public section

/-! # A common argument polydisc for the two lateral model transfers -/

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

inductive Slot
  | lower | upper | slow | unit | stretch | drift | start | stop
  deriving DecidableEq
instance : Fintype Slot := ⟨{.lower,.upper,.slow,.unit,.stretch,.drift,.start,.stop},by intro i; cases i <;> decide⟩

def cube (D : Pivots L r) : Disc Slot where
  origin
    | .lower => D.u
    | .upper => D.v
    | .stretch => 1
    | _ => 0
  radius
    | .lower => D.u/20
    | .upper => D.v/20
    | .stretch => 1/4
    | .unit => 2
    | _ => 1
  pos i := by cases i <;> simp [D.large,D.small]

def values (s : ℝ) (w : Point n Y) : Slot → ℂ
  | .lower => G.inner w
  | .upper => G.exit w
  | .slow => G.slow s w
  | .unit => G.unit s w
  | .stretch => G.stretch s w
  | .drift => G.drift s w
  | .start => (G.q w)⁻¹
  | .stop => (G.position w)⁻¹

def centres (s : ℝ) (y : Y) : Slot → ℂ
  | .lower => G.centre y
  | .upper => D.v
  | .unit => G.fixed s y
  | .stretch => 1
  | .start => G.atStart y
  | _ => 0

theorem centres_mem (ht : D.t=0 → 2 < D.u) (hs : 0 < s) (hs' : s ≤ 1) :
    MapsTo (G.centres s) J (cube D).within := by
  intro y hy i
  cases i
  case lower =>
    rw [mem_ball,dist_eq_norm]
    exact (G.centre_near hy).trans_le (show D.u/2000 ≤ D.u/20 by linarith [D.small])
  case unit => exact mem_ball_zero_iff.mpr (G.fixed_bound hs.le hs' hy)
  case start =>
    apply mem_ball_zero_iff.mpr
    change ‖G.atStart y‖ < 1
    unfold atStart; split
    · have hh := norm_sub_norm_le (D.u:ℂ) (G.centre y)
      rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg D.small.le] at hh
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (by linarith [ht ‹_›,G.centre_near hy])
    simp
  all_goals exact (cube D).centre _

theorem values_track [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (h : D.Book P s) (hs : 0 < s) (i : Slot) :
    P.Track G.air (fun w => G.values s w i) r.isLt.le (fun y => G.centres s y i) := by
  cases i
  · exact (G.inner_normal h).track
  · exact G.exit_track h
  · exact G.slow_track h hs
  · exact (G.unit_normal h).track
  · exact G.stretch_track h s
  · exact G.drift_track h hs
  · exact G.start_track h
  · exact G.position_track h

end Gauge
end Canvas
end Hilbert16.Flags.Layout
