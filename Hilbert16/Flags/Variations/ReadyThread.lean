module

public import Hilbert16.Flags.Variations.SenderGate
public import Hilbert16.Flags.Variations.RawThread
public import Hilbert16.Flags.Variations.ThreadCarry
public import Hilbert16.Flags.SeamReadiness

@[expose] public section

/-! Fixed forward rays and moving samples admit a common
description using the independent targets. -/

noncomputable section
open Function Filter Set Topology 
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {M A B U p : ℝ} {d k r : ℕ} {P : Profile n ι} {W : Set α} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "b" => (P.ordinary L bg)
attribute [local irreducible] sampleBorder Moving.points
variable [l.NeBot] (h : Readiness L bg y P g M)
variable {t : PanelGate l}
local notation "𝕋" => (rawTriple L bg y P g b)
local notation "𝒟" => (GateRegister.samples (rawGate L bg y P g b) t)
local notation "ℱ" => (GateRegister.individuals (rawGate L bg y P g b) t)
local notation "𝒲" => (GateTriple.groups 𝕋 t)
local notation "𝓒" => (Register.observed h.context (GateTriple.register 𝕋 t))
include h

variable (t)
theorem Readiness.sweeps : ∀ᶠ u in atTop,P.SupportsSweeps 𝒟 ℱ 𝒲 u := by
  apply Profile.SupportsSweeps.late h.context
  intro B p hp
  have hp' : 2≤p+2 := by linarith
  filter_upwards [h.prepared B (p+2) hp',h.returns t B (p+2) hp'] with A h₁ h₂
  obtain ⟨r,hr,_⟩ := h₁
  obtain ⟨d,hd,W,hW,_,ht⟩ := h₂
  exact hr.sender hd hW ht

variable {t}
theorem Readiness.threaded (hs : P.Safety 𝓒) :
    ∀ᶠ u in atTop,∀ v,P.Limited 𝓒 v → P.Threaded 𝓒 (((𝕋).register u).observed h.context) v := by
  let a := {PanelGate.basic l 0 with restore := fun _ _ _ d => d}
  filter_upwards [h.sweeps t,eventually_ge_atTop t,eventually_ge_atTop a] with u hu ht ha v hv
  exact rawTriple_threaded h.ready h.context h.carrier ha.2.2.1 ht hu hs hv

end Hilbert16.Flags.RealProfile
