module

public import Hilbert16.Flags.LinkAcross
public import Hilbert16.Flags.ProfileSaved
public import Hilbert16.Flags.Variations.ReadyThread

@[expose] public section

/-! Preservation of expansion tests after one more implicit equation. The inner test family is stable under all derivatives in the solving direction. -/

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

variable [l.NeBot] {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {F : (ι→ℂ)→L[ℂ]ℂ} {g' : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "N" => P.step v D
local notation "R'" => rawTriple L bg y N g' (Profile.ordinary N L bg)
variable (h : Readiness L bg y P g M) (h' : Readiness L bg y (P.step v D) g' M)
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
variable {C : L.Register bg y} {J : Set (ι→ℂ)}
local notation "𝒯" => (P.motion L bg v)
local notation "𝓑" => lift y
include h h' hf


variable {t : PanelGate l}

theorem Readiness.next_transport (hs : P.Safety (h.gate t)) (hv : P.Limited (h.gate t) v)
    (hx : P.valid L bg (h.gate t) J) (hy : 𝓑∈J) (hd : (h.gate t).panel.Fits J D)
    (hi : (𝒯).UnitSlopes L bg D (h.gate t) J)
    (E : (𝒯).Derivative L bg D (h.gate t) J)
    (ht : (h.gate t).Limits E.tree (E.tree.centerValue 𝓑)) :
    ∀ᶠ u in atTop,∀ q ≤ n+1,(h.gate t).panel.Transports (h'.gate u).panel J J q := by
  obtain ⟨r,hr,hr'⟩ := ((h.threaded hs).and (eventually_ge_atTop t)).exists
  have hsub := (h.prior r).trans (h.fewer hr')
  have hl : (h.gate t).Linked := (rawTriple_linked t).observed h.context
  have hw : (h.gate t).Watches h.context := Register.watches_observed h.context
  filter_upwards [h.next_across h' hf r hs hv hsub hl hw hx hy E ht] with u hu
  exact (hr v hv).transport h.context hw hx hs h.ready hy hu.1 hu.2 hd h'.ready.2.1 hi Subset.rfl

end Hilbert16.Flags.RealProfile
