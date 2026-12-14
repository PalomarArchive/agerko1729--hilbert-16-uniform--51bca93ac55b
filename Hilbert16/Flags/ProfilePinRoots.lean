module

public import Hilbert16.Flags.ProfilePinning

@[expose] public section

/-! The equations defining a profile hold at its restored
points on moving families and sufficiently late fixed rays. -/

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

variable {W : Set α}
def PinRoot (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) :=
  P.Pinned L bg y B A p d W (fun i x => P.solves (i.val+1) (P.regained bg (P.universeSample L B bg y 0) i x))

theorem pin_root (h : Deck.PreparedAt P L bg y B A p) :
    ∃ d>0,∃ W ∈ l,P.PinRoot L bg y B A p d W := by
  obtain ⟨r,hr,⟨b,hb,hg⟩,_⟩ := h
  obtain ⟨a,ha,he⟩ := hr 0
  let d := a+b
  have h := universeSample_origin (P:=P) (L:=L) (B:=B) (bg:=bg) (y:=y) (by omega : 0 < d)
  refine ⟨d+1,by omega,pin_sample (d:=d) fun i => ?_⟩
  filter_upwards [he (B:=0) _ _ (h.lower ha (by omega)) i,hg (B:=0) _ _ (h.lower hb (by omega)) i] with δ he hg
  obtain ⟨⟨H,hh⟩,hg⟩ := hg
  exact Accurate.solves he hh hg

theorem PinRoot.test (h : P.PinRoot L bg y B A p d W)
    (ht : P.Landing bg y T φ d) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,P.solves (i.val+1) (P.regained bg T i x) :=
  Pinned.test h ht ha i

end Profile
end Hilbert16.Flags.Layout
