module

public import Hilbert16.Interior.SectorResult
public import Hilbert16.Interior.SectorUnbounded

@[expose] public section

/-! # Lateral coefficient agreement is needed only at charge zero -/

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

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {H : Bool → ℕ → Point n Y → ℂ} {F : ℕ → Point n Y → ℂ} {g : Bool → Y → ℂ}

theorem pair_terms (h : ∀ e,P.Track G.air (H e 0) r.isLt.le (g e))
    (hs : ∀ e j,j ≠ 0 → P.Shift G.air (H e j) r.isLt.le)
    (he : EqOn (g false) (g true) J)
    (hh : ∀ j,∀ᶠ w in G.air,H (Tree.sign w) j w = F j w) : G.Terms F P (g true) := by
  intro j
  have hu (e : Bool) : ∃ U,P.Supports U r.isLt.le (j=0 ∧ True) (g true) ∧ U =ᶠ[G.air] H e j := by
    by_cases hj : j=0
    · subst j
      have hg : P.Track G.air (H e 0) r.isLt.le (g true) := by
        cases e
        · exact (h false).change (G.flight.plane.mono fun _ hw => hw.ord) (h true).analytic he
        exact h true
      obtain ⟨U,hU,hv⟩ := hg
      exact ⟨U,hU.imp And.right,hv⟩
    obtain ⟨U,hU,hv⟩ := hs e j hj
    exact ⟨U,hU.supports (fun hh => hj hh.1),hv⟩
  obtain ⟨U,hU,hu'⟩ := hu true
  obtain ⟨V,hV,hv⟩ := hu false
  refine ⟨_,hU.splice hV (Fin.le_last r),?_⟩
  filter_upwards [hu',hv,hh j] with w h₁ h₂ h₃
  rw [Tree.switchRow,h₁,h₂,← h₃]
  cases Tree.sign w <;> rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
