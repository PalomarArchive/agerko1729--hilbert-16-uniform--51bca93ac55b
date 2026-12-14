module

public import Hilbert16.Flags.ProfilePassage
public import Hilbert16.Flags.Variations.ReadyThread

@[expose] public section

/-! The old extended register differentiates every row in
each fixed direction. Its derivatives return to the same
later gate, independently of the chosen direction. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric


variable {M : ℝ} {t : PanelGate l} {J : Set (ι→ℂ)} {Z₀ : L.Register bg y} [l.NeBot]
local notation "b" => P.ordinary L bg
local notation "V" => rawTriple L bg y P g b
local notation "C" => GateTriple.register V t
local notation "S" => GateRegister.register (GateTriple.toGateRegister V) t
local notation "Λ" => moving l B
local notation "T" => Profile.motion L bg P (lift v)
local notation "hD" => Panels.Differentiates (Register.panel Z₀) J (GraphTangent.sense L bg T) (GraphTangent.atTip T) (n+1)
variable (h : Readiness L bg y P g M)
include h
variable {K : Set (ι→ℂ)} {a' : PanelGate l}

namespace Readiness

structure Progress (v : ι→ℝ) (D : Tree n Y (n+1)) (c : ℝ) : Prop where
  advances : ∀ B,Advance L B y v bg g D c
  next : Readiness L bg y (P.step (lift v) D) (inheritState v (field L bg g D) g) M
  passage : ∃ J,b ⁻¹' J ∈ 𝓝 (lift y) ∧ ∀ᶠ t in atTop,h.Passage t J v D

theorem progress (hs : h.Saved) (hf : h.Available D)
    (hd : RegularSignal L bg y P g v D c)
    {w' : Y→L[ℂ]ℂ} (hw : ∀ w ∈ (P₁).offsets,w-w' w • lift v ∈ P.offsets) :
    h.Progress v D c := by
  obtain ⟨J,hj,ht⟩ := h.saved_common hs hf
  obtain ⟨t,⟨hA,hf⟩,hS,hv⟩ := (ht.and (h.saved_controls hs)).exists
  obtain ⟨u,hu,hA',hf'⟩ := ((h.threaded hS).and ht).exists
  have hd' (w) := hu w (hv w)
  have hh' : (h.gate t).Watches h.context := Register.watches_observed h.context
  have hc := h.mem_target hj
  have hD' (w) := (hd' w).slope h.context hh' hA.1 hS h.ready hc hf hd.clean
  obtain ⟨K,_,hk,hk'⟩ := h.passage_of_derivatives hj hA' hf' hd.clean hd.nonzero hD'
  have hchecks : ∀ᶠ a in atTop,P.Checks ((V).register a) (lift v) D :=
    hk'.mono fun a ha => checks_fewer (h.prior a) ha.checks
  have hr := hd' (lift v)
  have hR := (h.prior u).trans hr.subset
  have h₀ := hr.differentiate h.context hh' hA.1 hS h.ready hc le_rfl
  have h₁ := hr.fits hf
  exact ⟨hd.advances h hR hj h₀ h₁,hd.solved h hR hj h₀ h₁ hchecks hw,K,hk,hk'⟩

end Readiness
end Hilbert16.Flags.RealProfile

