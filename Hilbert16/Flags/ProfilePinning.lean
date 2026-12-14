module

public import Hilbert16.Flags.ProfilePins
public import Hilbert16.Flags.ProfilePulses

@[expose] public section

/-! Uniform accuracy and scalar trial compatibility at
fixed anchors and for moving pointwise requests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

local notation "𝓜" => P.joint L B bg y d
local notation "𝓠" => P.pool L B bg y d
local notation "𝒯" => P.universeSample L B bg y d
local notation "𝕊" => Snapshot α n ι

variable {r s : ℕ} {W : Set α} {F : (ι→ℂ) →L[ℂ] ℂ}

def PinAccuracy (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (r k : ℕ) :=
  P.Pinned L bg y B A p d W (fun i => P.Accurate bg (P.universeSample L B bg y 0) i r k)

theorem Restorable.pins (h : P.Restorable L bg y A p r (fun _ => B)) (k : ℕ) :
    ∃ d > 0,∃ W ∈ l,P.PinAccuracy L bg y B A p d W r k := by
  obtain ⟨d,hd,h⟩ := h k
  refine ⟨d+1,by omega,pin_sample (d:=d) fun i => ?_⟩
  filter_upwards [h (B:=0) _ _ (universeSample_origin hd) i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx

theorem PinAccuracy.test (h : P.PinAccuracy L bg y B A p d W r k)
    (ht : P.Landing bg y T φ d) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,P.Accurate bg T i r k x := by
  filter_upwards [Pinned.test h ht ha i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx

def PinPulse (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) (s : ℕ) :=
  (P.step v D).Pinned L bg y B A p d W (fun i => P.Pulse bg (P.universeSample L B bg y 0) v D F i s)

theorem Pulses.pins (h : P.Pulses L bg y B A p v D F) :
    ∀ᶠ s : ℕ in atTop,∃ d ≥ s,0<s ∧ ∃ W ∈ l,P.PinPulse L bg y B A p d W v D F s := by
  filter_upwards [h] with s h
  obtain ⟨d,hd,hs,h⟩ := h
  refine ⟨d+1,by omega,hs,pin_sample (d:=d) fun i => ?_⟩
  filter_upwards [h _ _ (universeSample_origin (hs.trans_le hd)) i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx

theorem PinPulse.test (h : P.PinPulse L bg y B A p d W v D F s)
    (ht : (P.step v D).Landing bg y T φ d) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,P.Pulse bg T v D F i s x := by
  filter_upwards [Pinned.test h ht ha i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx

end Profile
end Hilbert16.Flags.Layout
