module

public import Hilbert16.Flags.ProfilePinning
public import Hilbert16.Flags.LandingTrial

@[expose] public section

/-! Recovery of a common independent parameter on discs, with uniform choice of precision for all directions. -/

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

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))


variable {W : Set α}
local notation "Z" => (T.sweep bg v (R s))

theorem PinAccuracy.grid [l.NeBot] (h : P.PinAccuracy L bg y B A (p+1) d W r (r+1))
    (hc : L.FreezeContext M y bg) (hA : 0 ≤ A) (hp : 2 ≤ p) (hs : p ≤ (s:ℝ)) (hd : 0<d) (hds : d ≤ s)
    (ht : P.Landing bg y T φ s) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (he : Carries T A p i e) (v : Y) :
    ∀ᶠ x in e,P.Grid L bg v i (proposed bg T x) (R s x) :=
  Grid.of_accurate (ht.seed.height.mono_left he.base) (Nat.lt_succ_self r)
    ((ht.carries hc hA hp hs he).apply (h.test ((ht.sweep v).lower hd hds) (discs.base.eventually ha) i))

theorem Grid.move {x : β} {a : ℂ} (h : P.Grid L bg v i (proposed bg T x) (R s x))
    (ha : ‖a‖ ≤ R s x) :
    P.arc L bg i v (𝒃 x) a = P.regained bg Z i (x,a) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (𝒃 x)) a) r := by
  have he := h.slide (a:=0) (b:=a) (by rw [norm_zero];exact (norm_nonneg _).trans ha)
    (by rwa [zero_add])
  rw [regained_zero,zero_add] at he
  exact ⟨he.1.trans (congrFun (regained_disc v (R s)) (x,a)),he.2⟩

end Profile
end Hilbert16.Flags.Layout
