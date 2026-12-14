module

public import Hilbert16.Interior.SectorStable
public import Hilbert16.Interior.SectorFamilyG

@[expose] public section

/-! # The separated simple-root trajectory at every faithful enlargement -/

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
variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {y : Y}
    (hm : Contour.Assigned E up U) (hb : 8 ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.G C E up φ R) C b d x)
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearG F E d (G.base ξ y) (z y))
    (hj : J ∈ 𝓝 y)
include hm hb hc ht hr hd hF hξ hz hp hj

theorem uniformG [CompleteSpace X] : L.UniformAction y (G.endpt (run ξ z (Contour.G C E up φ R))) (G.leadingG F up true ξ z 0) := by
  refine G.uniform hj ht ?_
  intro γ m _ a q H X' _ _ _ _ _ bg K t V D T p ho ha hh hδ he ht
  have hv (w) : T.base (ξ ∘ p) w = G.base ξ (p w) := by unfold base; rw [hδ]; rfl
  obtain ⟨E,hE,hg,hv',hu⟩ := T.freezing_familyG F hm hb hc ht hr hd hF (ξ:=ξ ∘ p) (z:=z ∘ p)
    (fun _ hx => (hξ _ (hh hx)).comp (ha _ hx)) (fun _ hx => (hz _ (hh hx)).comp (ha _ hx))
    (fun w hw => by rw [hv]; exact hp _ (hh hw)) ho
  refine ⟨E,hE,?_,hv',hu⟩
  rw [hg]; funext w
  unfold leadingG; rw [he,hv]; rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
