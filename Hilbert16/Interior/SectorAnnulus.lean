module

public import Hilbert16.Interior.SectorSigns
public import Hilbert16.Interior.SectorRing

@[expose] public section

/-! # Bounded analytic flag coefficients of the annular transfer -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {j k : ℕ}
  {ξ : Y → (X × Contour.Amps k) × Contour.Amps j} {z : Y → ℂ}


open Contour.Added
variable {S : Profile k} {E : Profile j} {β : Amplitudes j} {U : Assigned S E β}
    {φ : Contour.Phase (X × Contour.Amps k) (Contour.Amps j) → ℂ} (F : Source U x φ)

def flat (ξ : Y → (X × Contour.Amps k) × Contour.Amps j) (y : Y) : Ordinary X k j :=
  ((ξ y).1.1,Sum.elim (ξ y).1.2 (ξ y).2,G.delta y)

lemma flat_hol (h : AnalyticOnNhd ℂ ξ J) : AnalyticOnNhd ℂ (G.flat ξ) J := by
  intro y hy
  have he := h y hy
  have hu := analyticAt_fst.comp he
  refine (analyticAt_fst.comp hu).prod ((AnalyticAt.pi ?_).prod (G.hol y hy))
  intro i
  cases i with
  | inl i => exact analyticAt_pi_iff.mp (analyticAt_snd.comp hu) i
  | inr i => exact analyticAt_pi_iff.mp (analyticAt_snd.comp he) i

variable [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hb : D.Book P U.G.s) (ht : D.t=0 → 4*max 1 U.G.reach < D.u)
    (ha : AnalyticOnNhd ℂ ξ J) (hm : MapsTo (G.flat ξ) J F.J)
    (hz : AnalyticOnNhd ℂ z J) (hs : ∀ y∈J,‖z y‖ < 2)

omit [CompleteSpace Y] in
lemma home_track (hb : D.Book P s) (out : Bool) :
    P.Track G.air (fun w => Contour.home (G.site w) out / G.Q w)
      r.isLt.le (fun _ => if out then 1 else 0) := by
  cases out
  · exact (G.slow_track hb.one zero_lt_one).congr (G.flight.plane.mono fun _ h => h.slow_one)
  refine (G.stretch_track hb 1).congr (G.flight.plane.mono fun w h => ?_)
  change G.stretch 1 w = G.position w / G.Q w
  rw [stretch,position,Contour.loc,Complex.ofReal_one,one_mul,offset,mul_div_cancel_left₀ _ h.Q_ne]

include hb ht ha hm hz hs in
set_option maxHeartbeats 500000 in
theorem term_track [CompleteSpace X] (out e : Bool) (i : ℕ) :
    P.Track (G.signed e) (fun w => mterm F e (κ D w) (G.input ξ w) out i (z w.2))
      r.isLt.le (fun y => cterm F e (G.optional y) (G.flat ξ y) out i (z y)) := by
  let H := F.scene.rows out i
  have ho : IsOpen (Sector.Annulus.box F.J U.G) := (Sector.Root.open_box F.scene.openJ).prod (isOpen_ball.prod isOpen_ball)
  have hv := G.reading H ht U.G.pos U.G.small ho hb (dataH_hol out (G.flat_hol ha) hz)
    (dataH_mem out hm hs U.G) out e (u:=0) le_rfl
  have hh := ((G.home_track hb out).pow i).mul hv
  have hc y : (if out then 1 else 0 : ℂ)^i * G.origin H (dataH out (G.flat ξ) z) out e y =
      cterm F e (G.optional y) (G.flat ξ y) out i (z y) := by
    rw [G.origin_eq,G.centreH]; rfl
  refine ((hh.mono (G.signed_le e)).same hc).congr ?_
  filter_upwards [G.flight.plane.filter_mono (G.signed_le e),G.flight.node.filter_mono (G.signed_le e),G.point_sign e]
    with w hw hn he
  rw [Pi.mul_apply,G.read_eq,G.argsH _ _ out _ hw hn,he]
  rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
