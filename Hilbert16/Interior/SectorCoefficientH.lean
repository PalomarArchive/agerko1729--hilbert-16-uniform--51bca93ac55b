module

public import Hilbert16.Interior.SectorAnnulus
public import Hilbert16.Interior.SectorIntegralH

@[expose] public section

/-! # Charge coefficients obtained by the annular contour inverse -/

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

variable [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hb : D.Book P U.G.s) (ht : D.t=0 → 4*max 1 U.G.reach < D.u)
    (ha : AnalyticOnNhd ℂ ξ J) (hm : MapsTo (G.flat ξ) J F.J)
    (hz : AnalyticOnNhd ℂ z J) (hs : ∀ y∈J,‖z y‖ < 2)

open LogCircle
variable (e : Bool)

def outputH (ξ : Y → (X × Contour.Amps k) × Contour.Amps j) (z : Y → ℂ) (i : ℕ) (w : Point n Y) :=
  mcoeffH F e (κ D w) (G.input ξ w) (z w.2) i
def leadingH (ξ : Y → (X × Contour.Amps k) × Contour.Amps j) (z : Y → ℂ) (i : ℕ) (y : Y) :=
  csolH F e (G.optional y) (G.flat ξ y) (z y) i

include hb ht ha hm
set_option maxHeartbeats 500000 in
lemma term_rim [CompleteSpace X] (i : ℕ) :
    (P.over rim).Track (thicken (G.signed e) rim)
      (fun w => mterm F e (κ D (drop w)) (G.input ξ (drop w)) true i w.2.2)
      r.isLt.le (fun y => cterm F e (G.optional y.1) (G.flat ξ y.1) true i y.2) := by
  let R := G.over rim
  have hα : AnalyticOnNhd ℂ (ξ ∘ Prod.fst) (J ×ˢ rim) := fun _ hy => (ha _ hy.1).comp analyticAt_fst
  have hβ : MapsTo (R.flat (ξ ∘ Prod.fst)) (J ×ˢ rim) F.J := fun _ hy => hm hy.1
  have h₁ := R.term_track F (hb.over rim) ht hα hβ (z:=Prod.snd) (fun _ _ => analyticAt_snd)
    (fun _ h => (rim_size h.2).trans_lt one_lt_two) true e i
  exact h₁.mono (G.signed_over rim e)

include hz in
set_option maxHeartbeats 850000 in
theorem coefficientsH [CompleteSpace X] (ho : IsOpen J) (hZ : ∀ y∈J,‖z y/(F.D.r:ℂ)‖ ≤ 1/8)
    (hC : ∀ y∈J,∀ out t,‖t‖≤1 → ‖cterm F e (G.optional y) (G.flat ξ y) out 0 t - t‖ ≤ 1/50)
    (i : ℕ) (hM : ∀ᶠ w in G.signed e,∃ B,∀ out,Series.Stable (mterm F e (κ D w) (G.input ξ w) out) i B) :
    P.Track (G.signed e) (fun w => msolH F e (κ D w) (G.input ξ w) (z w.2) i)
      r.isLt.le (G.leadingH F e ξ z i) := by
  let W := fun w => mterm F e (κ D w) (G.input ξ w)
  let R := fun y => cterm F e (G.optional y) (G.flat ξ y)
  let A := fun y => z y/(F.D.r:ℂ)
  have hA : AnalyticOnNhd ℂ A J := fun _ hy => (hz _ hy).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  have h₁ := G.term_rim F hb ht ha hm e
  have h₂ (i) := (G.term_track F hb ht ha hm hA (fun y hy => (hZ y hy).trans_lt (by norm_num)) false e i).over rim
  let Q := P.over rim
  have h₃ := (Q.ordinary (g:=Prod.snd) (fun _ _ => analyticAt_snd) r.isLt.le).track (a:=thicken (G.signed e) rim)
  have h₄ := Track.integrand (F:=fun w => W (drop w) true) (H:=fun w => W (drop w) false)
    (R:=fun y => R y.1 true) (S:=fun y => R y.1 false)
    (d:=fun w => A w.2.1) (v:=fun y => A y.1) h₁ h₂ h₃ (fun _ h => h.2)
    (fun y h => near_difference (hZ _ h.1) (hC _ h.1 true _ (rim_size h.2))
      (hC _ h.1 false _ ((hZ _ h.1).trans (by norm_num)))) i
  have ht : ∀ᶠ w in G.signed e, ContinuousOn (Series.integrand (W w true) (W w false) (A w.2) i) rim := by
    filter_upwards [hM,G.signed_ord e] with w hh hw
    obtain ⟨_,hu⟩ := hh
    exact (hu true).cont (hu false) (hZ _ hw) i le_rfl
  have h₅ := Track.integral (F:=fun w => Series.integrand (W w true) (W w false) (A w.2) i)
    (G:=fun y => Series.integrand (R y true) (R y false) (A y) i) ho (G.signed_ord e) h₄ ht
  exact (Track.const (F.D.r:ℂ)).mul h₅

omit ht ha hm [CompleteSpace Y] in
theorem shiftH (i : ℕ) (h : P.Track (G.signed e) (fun w => msolH F e (κ D w) (G.input ξ w) (z w.2) i)
      r.isLt.le (G.leadingH F e ξ z i)) :
    P.Shift (G.signed e) (G.outputH F e ξ z i) r.isLt.le := by
  obtain ⟨V,hv,he⟩ := G.prefactor_shift hb i (U.G.K+1)
  have hw : P.Shift (G.signed e) (fun w => scalar U.G (G.site w)^i) r.isLt.le := by
    refine ⟨V,hv,(he.filter_mono (G.signed_le e)).mono fun w hw => ?_⟩
    change V w = (G.Q w/Sector.Root.Scene.ratio U.G.s (G.q w) (G.Q w)^(U.G.K+1))^i
    rwa [G.slow_eq]
  exact hw.mul h.shift

end Gauge
end Canvas
end Hilbert16.Flags.Layout
