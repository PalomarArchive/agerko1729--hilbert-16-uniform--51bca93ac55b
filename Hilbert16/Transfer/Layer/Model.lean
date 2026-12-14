module

public import Hilbert16.Transfer.Layer.Optimal
public import Hilbert16.Transfer.One.Certified

@[expose] public section

/-! Recursive expansion on a flag of the actual opposing-layer endpoint. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}

open Flags
variable [CompleteSpace Y] {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → Y → ℂ} {r : Fin (n+1)} {c : Fin (n+1) → ℝ} {ρ : ℝ} {a : Y → ℂ}
  (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) (hp : 0 < ρ)
  (ha : AnalyticOnNhd ℂ a J) (hb : ∀ j, AnalyticOnNhd ℂ (bg j) J)

def model : L.Model bg J where
  r := r
  c := c
  γ := 1
  ρ := ρ
  pos := one_pos
  rate := hp
  dep := hr
  support := hc
  a := a
  endpt := D.endpt
  g := Columns.columns D.family
  E := fun _ => D.family.cutoff hp
  background := hb
  affine := ha
  analytic := fun k v _ m => Columns.analytic D.family k v m
  bound := fun k v _ m _ hy => Columns.bound D.family k v m hy
  endpoint u Q h hu := by
    obtain ⟨_,hs,_,hu⟩ := hu
    have ht := hu.mono fun _ hx => hs hx
    exact ⟨⟨D.L.radius,(D.eventually_endpoint h ht).mono fun _ hx => ⟨hx.analytic,hx.norm⟩⟩,
      D.approximates h ht⟩

theorem certified [l.NeBot] : ∃ T : Tree n Y (n+1),
    T.root = (D.model hr hc hp ha hb).value ∧ L.Certified bg J T le_rfl ∧
    ∀ᶠ A in atTop, L.HoloAll A bg J T.root :=
  (D.model hr hc hp ha hb).certified

end Data
end Hilbert16.Transfer.Layer
