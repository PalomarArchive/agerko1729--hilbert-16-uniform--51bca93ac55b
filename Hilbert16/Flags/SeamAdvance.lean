module

public import Hilbert16.Flags.SeamSturdy
public import Hilbert16.Flags.SeamLift

@[expose] public section

/-! Only the pivot needs new estimates. The previously
solved coordinates are sampled on the shifted arcs. -/

noncomputable section
open Function Set Filter Topology Complex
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

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {H : Point n (ι→ℂ)→ℂ}

structure Advance (L : Layout f l n) (B : ℝ) (y v : ι→ℝ)
    (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (D : Tree n Y (n+1)) (c : ℝ) : Prop where
  hol : Hol (moving l B) y L bg g D.root
  value : Measured L B y (field L bg g D) 0 0
  speed : Measured L B y (fun a => partialSlot v (field L bg g D a)) c 0
  unit : c ≠ 0
  reads : ∀ N,Readable L B y v (field L bg g D) N

variable [l.NeBot] (hf : Advance L B y v bg g D c)
include hf

lemma Advance.pivots : Pivot (moving l B) y v F c ∧ ∀ᶠ x in l,Pivot (fixed x) y v F c := by
  have hh := (hf.reads 0).both
  have hu := hf.value.both
  have hv := hf.speed.both
  refine ⟨⟨hh.1.regular,Observes.value hu.1,Observes.value hv.1,hf.unit⟩,?_⟩
  filter_upwards [hh.2,hu.2,hv.2] with x hh hu hv
  exact ⟨hh.regular,hu.value,hv.value,hf.unit⟩

lemma Carrier.advance (h : Carrier L B y bg P g y') :
    Carrier L B y bg P₁ g₁ y' := by
  have hp := hf.pivots
  refine ⟨h.charts.step hp.1,fun N => (h.states N).step hp.1 (hf.reads N).both.1,fun N => ?_⟩
  filter_upwards [h.fixedStates N,hp.2,(hf.reads N).both.2] with a hg hp hs
  exact hg.step hp hs

theorem Section.advance (h : Section L B y bg P g y') :
    Section L B y bg P₁ g₁ y' :=
  ⟨h.toCarrier.advance hf,h.sound.step h.charts hf.hol hf.pivots.1,h.retracts.step⟩

end Hilbert16.Flags.RealProfile

