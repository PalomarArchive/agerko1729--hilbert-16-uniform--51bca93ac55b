module

public import Hilbert16.Interior.SectorOffset

@[expose] public section

/-! # Displacement of the analytic arguments below the primary release -/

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

variable [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (h : D.Book P s)

omit [l.NeBot] in
theorem detune_track {W : Point n Y → ℂ} (hw : P.Track G.air W r.isLt.le 0) :
    P.Track G.air (fun w => G.delta w.2*W w) r.isLt.le 0 := by
  have he := (P.ordinary G.hol r.isLt.le).track.mul hw
  rwa [mul_zero] at he

include h
theorem offset_track : P.Track G.air G.offset r.isLt.le 0 := by
  have h₁ := G.detune_track (G.slow_track h.one zero_lt_one)
  have h₂ := G.detune_track (G.residue_track h.one zero_lt_one)
  have hv := h₁.combine h₂ (F:=Contour.principal.g) (fun _ _ => regular)
  have hh : (fun _ : Y => Contour.principal.g (0,0)) = 0 := funext fun _ => zero
  simp only [Pi.zero_apply,hh] at hv
  exact hv.congr (G.flight.plane.mono fun _ hw => hw.offset.symm)

theorem stretch_track (u : ℝ) : P.Track G.air (G.stretch u) r.isLt.le 1 := by
  let F := fun z : ℂ => Complex.exp ((u:ℂ)*z)
  have he := (G.offset_track h).map (F:=F) (fun _ _ => (analyticAt_const.mul analyticAt_id).cexp)
  have hh : F ∘ (0:Y → ℂ) = 1 := by ext; simp [F]
  rwa [hh] at he

theorem exit_track : P.Track G.air G.exit r.isLt.le (fun _ => D.v) := by
  have he := (G.outer_normal h).track.mul (G.stretch_track h 1)
  rwa [mul_one,← G.exit_eq] at he

theorem drift_track (hs : 0 < s) : P.Track G.air (G.drift s) r.isLt.le 0 := by
  have he := (G.residue_track h hs).add ((G.slow_track h hs).mul (G.offset_track h))
  rw [mul_zero,add_zero] at he
  exact he.congr (G.flight.drift_eq s).symm

theorem position_track : P.Track G.air (fun w => (G.position w)⁻¹) r.isLt.le 0 := by
  have hv := (G.exit_track h).map (F:=Inv.inv) (fun _ _ => analyticAt_id.inv (Complex.ofReal_ne_zero.mpr D.large.ne'))
  have he := hv.mul ((h.inverse V D.high le_rfl).track)
  have hh : (Inv.inv ∘ (fun _ : Y => (D.v:ℂ))) * (fun _ => 0) = 0 := by ext; simp
  rw [hh] at he
  refine he.congr (G.flight.plane.mono fun w hw => ?_)
  simp only [Pi.mul_apply,comp_apply,exit,inv_div]
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hw.hi_ne,one_mul]

def atStart (y : Y) : ℂ := if D.t=0 then (G.centre y)⁻¹ else 0

theorem start_track : P.Track G.air (fun w => (G.q w)⁻¹) r.isLt.le G.atStart := by
  by_cases ht : D.t=0
  · have hv : AnalyticOnNhd ℂ G.atStart J := by
      have hu : G.atStart = fun y => (G.secondary.a y)⁻¹ := funext fun _ => by simp [atStart,centre,ht]
      rw [hu]
      intro y hy
      exact (G.secondary.analytic _ hy).inv (right_ne (right_near D.small ((G.near ht _ hy).le.trans (by linarith [D.small]))))
    refine (P.ordinary hv _).track.congr (.of_forall fun w => ?_)
    simp [atStart,centre,q,ht]
  have hi := G.secondary.reciprocal (ρ:=D.u) (Pivots.proper_view V) (D.valid ht) D.lt.le D.small.ne'
  have he := (P.plain (h.primary V) hi).lower V.nonzero
  rw [show G.atStart = fun _ => 0 from funext fun _ => by simp [atStart,ht]]
  exact (Normal.track he).congr (.of_forall fun w => by simp [q,ht])

end Gauge
end Canvas
end Hilbert16.Flags.Layout
