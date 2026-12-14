module

public import Hilbert16.Interior.SectorCoefficientH
public import Hilbert16.Interior.SectorFocus
public import Hilbert16.Transfer.Matched.Diagonal

@[expose] public section

/-! # The limiting ordinary function for a separated annular trajectory -/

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
    {φ : Contour.Phase (X × Contour.Amps k) (Contour.Amps j) → ℂ} (F : Source U x φ) {R d : ℝ}

structure NearH (d : ℝ) (v : Ordinary X k j) (a : ℂ) : Prop where
  mem : v∈F.J
  slow : ‖v.2.1 ∘ Sum.inl‖*Contour.widthG S ≤ F.T.span
  fast : ‖v.2.1 ∘ Sum.inr‖*Contour.widthH β ≤ F.T.span
  param : dist (v.1,v.2.1 ∘ Sum.inl) (x,0) < d
  active : ‖v.2.1 ∘ Sum.inr‖ < d
  state : ‖a‖ < d

variable (hm : Contour.Margin E β C b) (hk : 1+2*U.G.s*U.G.K ≤ U.G.s*C)
    (hb : 8*max 1 U.G.reach ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.H C S E β φ R) C b d (x,0))
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearH F d (G.flat ξ y) (z y))

include hb hc ht hp
include hm hk hr in
theorem regularH : ∀ᶠ w in G.air,Regular F (Tree.sign w) C R (κ D w) (G.input ξ w) := by
  have H := G.flight
  have hv := le_max_left 1 U.G.reach
  filter_upwards [H.plane,H.admissible hc (fun h => by linarith [ht h]),H.far ht,H.bounds,
    H.gate.eventually_ge_atTop 1] with w hw hu he hi hj
  have hy := hp _ hw.ord
  exact ⟨hu,⟨hb.trans_lt he,hk⟩,hm.increase E β he.le,hy.mem,hy.slow,hy.fast,by linarith [F.D.pos],hj,hi.1⟩

include hd hF in
theorem safeH : ∀ᶠ w in G.air,(Contour.H C S E β φ R).Safe (G.input ξ w,z w.2) ∧ ‖z w.2‖ ≤ R := by
  have hv := le_max_left 1 U.G.reach
  have H := G.safe _ hc (fun h => by rw [max_eq_right (by linarith)]; exact ht h) hF
    (ξ:=ξ) (z:=z) (fun y hy => ⟨(hp y hy).param,(hp y hy).active,(hp y hy).state⟩)
  exact H.and (G.flight.plane.mono fun _ h => ((hp _ h.ord).state.le.trans hd))

include hm hk hr hd hF
theorem equalH : EqOn (G.leadingH F false ξ z 0) (G.leadingH F true ξ z 0) J := by
  intro y hy
  have hv := hp y hy
  exact (G.anchor ht hy false).agreeH hb hc hk hm (G.small _ hy) hv.mem hv.slow hv.fast hr hF hv.param hv.active hv.state
    (hv.state.le.trans hd) (G.anchor ht hy true)

include hξ hz in
theorem centreH_limit : G.Centre (run ξ z (Contour.H C S E β φ R)) (G.leadingH F true ξ z 0) := by
  refine centre_of_signed (g:=fun e => G.leadingH F e ξ z 0) ?_ (G.equalH F hm hk hb hc ht hr hd hF hp)
  intro e a hl y hy hv
  have he := hl.trans (G.signed_le e)
  have T := G.focus (b:=U.G.reach) U.G.pos (fun h => by linarith [ht h,le_max_left 1 U.G.reach]) hl hy hv
  exact T.annulus (x:=G.input ξ) (a:=z ∘ Prod.snd) (escapes he) ((G.regularH F hm hk hb hc ht hr hp).filter_mono he)
    ((G.flat_hol hξ y hy).continuousAt.tendsto.comp hv) (hp _ hy).mem hr ((G.safeH F hb hc ht hd hF hp).filter_mono he)
    ((hz y hy).continuousAt.tendsto.comp hv)

theorem boundsH : G.Bounds U.G.s (run ξ z (Contour.H C S E β φ R))
    (fun i w => G.outputH F (Tree.sign w) ξ z i w) := by
  intro a h k d hu
  have he := (h.approach.annulus (x:=G.input ξ) (a:=z ∘ Prod.snd) hr
    ((G.regularH F hm hk hb hc ht hr hp).filter_mono h.ambient) ((G.safeH F hb hc ht hd hF hp).filter_mono h.ambient) k)
  exact he.estimate (by rwa [mul_right_comm,mul_assoc] at hu)

end Gauge
end Canvas
end Hilbert16.Flags.Layout
