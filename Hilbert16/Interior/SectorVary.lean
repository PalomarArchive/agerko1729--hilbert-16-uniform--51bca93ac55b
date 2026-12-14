module

public import Hilbert16.Interior.SectorSigns
public import Hilbert16.Interior.LinkUniformSmall

@[expose] public section

/-! # Independently varying both endpoints of the separated contour -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Canvas
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout g m q} {r : Fin (n+1)}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {c : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
  {V : L.View bg J r} {D : Pivots L r}

namespace Gauge
variable (G : Gauge D V)

def stationary : V.shift.Clock where
  c := G.secondary.c
  dep := G.secondary.dep
  a := G.secondary.a ∘ shiftOrd
  analytic _ h := (G.secondary.analytic _ h.2).comp (analytic_shiftOrd _)

def vary : Gauge D V.shift where
  primary := G.primary.vary r D.v
  secondary := if D.t=0 then G.stationary else G.secondary.vary D.t D.u
  delta := G.delta ∘ shiftOrd
  hol _ hx := (G.hol _ hx.2).comp (analytic_shiftOrd _)
  small _ hx := G.small _ hx.2
  near ht x hx := by rw [ite_eq_left ht]; exact G.near ht _ hx.2

theorem vary_site (w : Point n (Y × Point n Y)) : G.vary.site w = G.site (shiftPoint w) := by
  have hv : G.vary.len w = G.len (shiftPoint w) := G.primary.vary_high r D.v w
  unfold site; rw [hv]
  unfold Gauge.q
  by_cases he : D.t=0
  · rw [ite_eq_left he,ite_eq_left he,show G.vary.secondary=G.stationary from ite_eq_left he]
    rfl
  rw [ite_eq_right he,ite_eq_right he,show G.vary.secondary=G.secondary.vary D.t D.u from ite_eq_right he,
    G.secondary.vary_high]
  rfl

theorem vary_optional (x : Y × Point n Y) : G.vary.optional x = G.optional (shiftOrd x) := by
  by_cases he : D.t=0
  · simp only [optional,centre,ite_eq_left he,show G.vary.secondary=G.stationary from ite_eq_left he]
    rfl
  simp only [optional,ite_eq_right he]

end Gauge
end Hilbert16.Flags.Layout.Canvas
