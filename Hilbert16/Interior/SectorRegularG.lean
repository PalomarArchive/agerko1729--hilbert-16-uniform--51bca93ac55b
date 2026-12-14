module

public import Hilbert16.Interior.SectorCoefficientG
public import Hilbert16.Interior.SectorFocus
public import Hilbert16.Transfer.Matched.Overlap

@[expose] public section

/-! # The limiting ordinary function for a separated simple-root trajectory -/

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
    {E : Profile j} {up : Bool} {R d : ℝ}

structure NearG (E : Profile j) (d : ℝ) (v : Contour.Phase X (Contour.Amps j)) (a : ℂ) : Prop where
  mem : v∈F.J
  feed : ‖v.2.1‖*Contour.widthG E ≤ F.T.span
  param : dist v.1 x < d
  active : ‖v.2.1‖ < d
  state : ‖a‖ < d

variable (hm : Contour.Assigned E up U) (hb : 8 ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.G C E up φ R) C b d x)
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearG F E d (G.base ξ y) (z y))

include hb hc ht hp
include hm hr in
theorem regularG : ∀ᶠ w in G.air,Contour.Regular F E up (Tree.sign w) C R (κ D w) (G.input ξ w) := by
  have H := G.flight
  filter_upwards [H.plane,H.admissible hc (fun h => by linarith [ht h]),H.far ht,H.bounds,
    H.gate.eventually_ge_atTop 1] with w hw hu he hi hj
  have hy := hp _ hw.ord
  exact ⟨hm,hu,hb.trans_lt he,hy.mem,hy.feed,by linarith [F.D.pos],hj,hi.1⟩

include hd hF in
theorem safeG : ∀ᶠ w in G.air,(Contour.G C E up φ R).Safe (G.input ξ w,z w.2) ∧ ‖z w.2‖ ≤ R := by
  have H := G.safe _ hc (fun h => by rw [max_eq_right (by linarith)]; exact ht h) hF
    (ξ:=ξ) (z:=z) (fun y hy => ⟨(hp y hy).param,(hp y hy).active,(hp y hy).state⟩)
  exact H.and (G.flight.plane.mono fun _ h => ((hp _ h.ord).state.le.trans hd))

include hm hr hd hF
theorem equalG : EqOn (G.leadingG F up false ξ z 0) (G.leadingG F up true ξ z 0) J := by
  intro y hy
  have hv := hp y hy
  exact (G.anchor ht hy false).agreeG hb hc (G.small _ hy) hm hv.mem hv.feed hr hF hv.param hv.active hv.state
    (hv.state.le.trans hd) (G.anchor ht hy true)

include hξ in
theorem centreG_limit : G.Centre (run ξ z (Contour.G C E up φ R)) (G.leadingG F up true ξ z 0) := by
  refine centre_of_signed (g:=fun e => G.leadingG F up e ξ z 0) ?_ (G.equalG F hm hb hc ht hr hd hF hp)
  intro e a hl y hy hv
  have he := hl.trans (G.signed_le e)
  have T := G.focus (b:=1) U.pos (fun h => by rw [max_self]; linarith [ht h]) hl hy hv
  exact T.root (x:=G.input ξ) (a:=z ∘ Prod.snd) (escapes he) ((G.regularG F hm hb hc ht hr hp).filter_mono he)
    ((G.base_hol hξ y hy).continuousAt.tendsto.comp hv) (hp _ hy).mem hr ((G.safeG F hb hc ht hd hF hp).filter_mono he) (z y)

theorem boundsG : G.Bounds 1 (run ξ z (Contour.G C E up φ R))
    (fun i w => G.outputG F up (Tree.sign w) ξ z i w) := by
  intro a h k d hu
  rw [mul_one] at hu
  have he := (h.approach.root (x:=G.input ξ) (a:=z ∘ Prod.snd) hr
    ((G.regularG F hm hb hc ht hr hp).filter_mono h.ambient) ((G.safeG F hb hc ht hd hF hp).filter_mono h.ambient) k).estimate hu
  simp only [total,damp,Complex.ofReal_one,neg_one_mul]
  exact he

end Gauge
end Canvas
end Hilbert16.Flags.Layout
