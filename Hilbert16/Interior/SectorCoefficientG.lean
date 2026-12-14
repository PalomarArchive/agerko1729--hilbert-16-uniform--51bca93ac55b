module

public import Hilbert16.Interior.SectorSimple
public import Hilbert16.Interior.SectorTrace

@[expose] public section

/-! # Charge coefficients obtained by the simple-root contour inverse -/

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
  {ξ : Y → X × Contour.Amps j} {z : Y → ℂ}

open Sector.Root
variable {U : Mesh (Fin j)} {φ : Contour.Phase X (Contour.Amps j) → ℂ} (F : Source U x φ)
    [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hb : D.Book P U.s) (ht : D.t=0 → 4 < D.u)
    (ha : AnalyticOnNhd ℂ ξ J) (hm : MapsTo (G.base ξ) J F.J)
    (hz : AnalyticOnNhd ℂ z J) (hs : ∀ y∈J,‖z y‖ < 2)

open LogCircle
variable (up e : Bool)

def outputG (ξ : Y → X × Contour.Amps j) (z : Y → ℂ) (k : ℕ) (w : Point n Y) :=
  Contour.mcoeffG F up e (κ D w) (G.input ξ w) (z w.2) k
def leadingG (ξ : Y → X × Contour.Amps j) (z : Y → ℂ) (k : ℕ) (y : Y) :=
  Contour.ccoeffG F up e (G.optional y) (G.base ξ y) (z y) k

include hb ht ha hm
set_option maxHeartbeats 500000 in
lemma spot_rim [CompleteSpace X] :
    (P.over rim).Track (thicken (G.signed e) rim)
      (fun w => Contour.mspot F e (κ D (drop w)) (G.input ξ (drop w)) up w.2.2)
      r.isLt.le (fun y => Contour.cspot F e (G.optional y.1) (G.base ξ y.1) up y.2) := by
  let R := G.over rim
  have hα : AnalyticOnNhd ℂ (ξ ∘ Prod.fst) (J ×ˢ rim) := fun _ hy => (ha _ hy.1).comp analyticAt_fst
  have hβ : MapsTo (R.base (ξ ∘ Prod.fst)) (J ×ˢ rim) F.J := fun _ hy => hm hy.1
  have h₁ := R.pie_track F (hb.over rim) ht hα hβ (z:=Prod.snd) (fun _ _ => analyticAt_snd)
    (fun _ h => (rim_size h.2).trans_lt one_lt_two) up e .value
  exact h₁.mono (G.signed_over rim e)

include hz in
theorem coefficientsG [CompleteSpace X] (ho : IsOpen J) (hZ : ∀ y∈J,‖z y/(F.D.r:ℂ)‖ < 2)
    (hC : ∀ y∈J,∀ t∈rim,‖Contour.cspot F e (G.optional y) (G.base ξ y) up t - t‖ ≤ 1/4)
    (hM : ∀ᶠ w in G.signed e,Near (Contour.mspot F e (κ D w) (G.input ξ w) up)) (k : ℕ) :
    P.Track (G.signed e) (G.outputG F up e ξ z k) r.isLt.le (G.leadingG F up e ξ z k) := by
  let W := fun w => Contour.mspot F e (κ D w) (G.input ξ w) up
  let A := fun w => Contour.mloadG F up e (κ D w) (G.input ξ w) (z w.2)
  let U := fun y => Contour.cspot F e (G.optional y) (G.base ξ y) up
  let B := fun y => Contour.cloadG F up e (G.optional y) (G.base ξ y) (z y)
  have h₁ := G.spot_rim F hb ht ha hm up e
  have h₂ := (G.load_track F hb ht ha hm hz hZ up e).over rim
  let Q := P.over rim
  have h₃ := (Q.ordinary (g:=Prod.snd) (fun _ _ => analyticAt_snd) r.isLt.le).track (a:=thicken (G.signed e) rim)
  have h₄ := Track.log_term (W':=W ∘ drop) (g':=U ∘ Prod.fst) h₃ (fun _ h => h.2) h₁ h₂
    (fun _ h => hC _ h.1 _ h.2) k
  have h₅ := Track.integral (F:=fun w => LogCircle.term (W w) (A w) k)
    (G:=fun y => LogCircle.term (U y) (B y) k) ho (G.signed_ord e) h₄ (hM.mono fun _ h => h.term_cont k)
  exact (Track.const (F.D.r:ℂ)).mul h₅

end Gauge
end Canvas
end Hilbert16.Flags.Layout
