module

public import Hilbert16.Interior.SectorClockBook
public import Hilbert16.Interior.ContourNode

@[expose] public section

/-! # The affine clocks and their scale units -/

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

structure Gauge (D : Pivots L r) (V : L.View bg J r) where
  primary : V.Clock
  secondary : V.Clock
  delta : Y → ℂ
  hol : AnalyticOnNhd ℂ delta J
  small : ∀ y ∈ J,‖delta y‖ < Interior.Contour.width
  near : D.t = 0 → ∀ y ∈ J,‖secondary.a y-(D.u:ℂ)‖ < D.u/2000

namespace Gauge
open Interior
variable {P} (G : Gauge D V)

def len := G.primary.high r D.v
def q (w : Point n Y) := if D.t = 0 then G.secondary.a w.2 else G.secondary.high D.t D.u w
def Q (w : Point n Y) := G.q w+G.len w
def site (w : Point n Y) : Contour.Site := (G.q w,G.len w,G.delta w.2)
def inner (w : Point n Y) := G.q w/D.clock w
def outer (w : Point n Y) := G.Q w/w.1 r
def centre (y : Y) := if D.t = 0 then G.secondary.a y else (D.u:ℂ)

theorem centre_near {y : Y} (hy : y∈J) : ‖G.centre y-(D.u:ℂ)‖ < D.u/2000 := by
  unfold centre
  split
  · exact G.near ‹_› y hy
  simpa using (div_pos D.small (by norm_num : (0:ℝ)<2000))

variable [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (h : D.Book P s)
include h
theorem inner_normal : P.Normal G.inner r.isLt.le G.centre := by
  by_cases ht : D.t=0
  · rw [show G.centre = G.secondary.a from funext fun y => by simp [centre,ht]]
    exact (P.ordinary G.secondary.analytic r.isLt.le).congr (fun w _ => by simp [inner,q,Pivots.clock,ht])
  rw [show G.centre = (fun _ => (D.u:ℂ)) from funext fun y => by simp [centre,ht]]
  exact (h.normalized V G.secondary (ρ:=D.u) (D.valid ht) D.lt.le).congr
    (fun w _ => by simp [inner,q,Pivots.clock,ht])

include V in
theorem ratio_normal : P.Normal (fun w => D.clock w/w.1 r) r.isLt.le (fun _ => 0) := by
  by_cases ht : D.t=0
  · exact (h.inverse V D.high le_rfl).congr (fun w _ => by simp [Pivots.clock,ht])
  have hp := V.ratio (Pivots.proper_view V) D.high le_rfl (D.valid ht) D.lt
  exact ((P.plain (h.primary V) hp).lower V.nonzero).congr fun w _ => by simp [Pivots.clock,ht]

theorem outer_normal : P.Normal G.outer r.isLt.le (fun _ => D.v) := by
  have ht := Normal.mul (G.inner_normal h) (ratio_normal (V:=V) h)
  have hl := h.normalized V G.primary (ρ:=D.v) D.high le_rfl
  have hh : P.Normal (fun w => G.inner w*(D.clock w/w.1 r)+G.len w/w.1 r) r.isLt.le (fun _ => D.v) :=
    (Normal.add ht hl).change id fun _ => funext fun y => by simp
  refine hh.congr fun w hw => ?_
  have hc : D.clock w ≠ 0 := by rw [D.clock_eq hw]; exact Complex.exp_ne_zero _
  simp only [inner,outer,Q,add_div,div_mul_div_cancel₀ hc]

end Gauge
end Canvas
end Hilbert16.Flags.Layout
