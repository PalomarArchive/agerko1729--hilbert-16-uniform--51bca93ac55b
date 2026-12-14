module

public import Hilbert16.Flags.ProfileSaved
public import Hilbert16.Flags.RegularSignal

@[expose] public section

/-! A criterion at the level of the triangular complex
profile for replaying one regular scalar solve. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable [l.NeBot] {Q : Profile n ι} {g' : α → ℂ × (ι→ℂ) → ι→ℂ} {M' : ℝ}

def Readiness.CarriesTo (h : Readiness L bg y P g M) (h' : Readiness L bg y Q g' M') :=
  ∀ K,b ⁻¹' K ∈ 𝓝 (lift y) → ∀ᶠ t in atTop,∃ z : PanelGate l,∃ J ⊆ K,
    b ⁻¹' J ∈ 𝓝 (lift y) ∧ (h.gate t).panel.Transports (h'.gate z).panel J J (n+1)

structure Transitions : Prop where
  step : ∀ {α ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
    {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ} {v : ι→ℝ} {A : Tree n (ι→ℂ) (n+1)}
    {c : ℝ} {F : (ι→ℂ)→L[ℂ]ℂ},
    ∀ (h : Readiness L bg y P g M),h.Saved → h.Available A → RegularSignal L bg y P g v A c →
      (∀ w ∈ (P.step (lift v) A).offsets,w-F w • lift v ∈ P.offsets) →
      Pivot (moving l 0) y v (field L bg g A) c ∧
      ∃ h' : Readiness L bg y (P.step (lift v) A) (inheritState v (field L bg g A) g) M,
        h'.Saved ∧ h.CarriesTo h'

end Hilbert16.Flags.RealProfile
