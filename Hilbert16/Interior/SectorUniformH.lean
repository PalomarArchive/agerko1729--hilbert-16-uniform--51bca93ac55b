module

public import Hilbert16.Interior.SectorStable
public import Hilbert16.Interior.SectorFamilyH

@[expose] public section

/-! # The separated annular trajectory at every faithful enlargement -/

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
variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {y : Y}
    (hm : Contour.Margin E β C b) (hk : 1+2*U.G.s*U.G.K ≤ U.G.s*C)
    (hb : 8*max 1 U.G.reach ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.H C S E β φ R) C b d (x,0))
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearH F d (G.flat ξ y) (z y))
    (hj : J ∈ 𝓝 y)
include hm hk hb hc ht hr hd hF hξ hz hp hj

theorem uniformH [CompleteSpace X] : L.UniformAction y (G.endpt (run ξ z (Contour.H C S E β φ R))) (G.leadingH F true ξ z 0) := by
  refine G.uniform hj ht ?_
  intro γ m _ a q H X' _ _ _ _ _ bg K t V D T p ho ha hh hδ he ht
  have hv (w) : T.flat (ξ ∘ p) w = G.flat ξ (p w) := by unfold flat; rw [hδ]; rfl
  obtain ⟨E,hE,hg,hv',hu⟩ := T.freezing_familyH F hm hk hb hc ht hr hd hF (ξ:=ξ ∘ p) (z:=z ∘ p)
    (fun _ hx => (hξ _ (hh hx)).comp (ha _ hx)) (fun _ hx => (hz _ (hh hx)).comp (ha _ hx))
    (fun w hw => by rw [hv]; exact hp _ (hh hw)) ho
  refine ⟨E,hE,?_,hv',hu⟩
  rw [hg]; funext w
  unfold leadingH; rw [he,hv]; rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
