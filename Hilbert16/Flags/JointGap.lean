module

public import Hilbert16.Flags.Variations.Gaps

@[expose] public section

/-! The transition estimate used by the next regular equation. -/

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


def PivotGap (P : Profile n ι) (bg : Fin (n+1) → Y → ℂ) (T : L.TargetFamily m B («Y»:=ι→ℂ))
    (D : Tree n Y (n+1)) (i : Fin (n+1)) (e : Filter β) :=
  Expansion.Decays e (fun x => height i (P.regained bg T i x))
    (fun x => (D.centralBranch (i.val+1)).root (P.regained bg T i x) -
      (D.centralBranch ((prev i).val+1)).root (P.regained bg T (prev i) x))

def PivotGaps (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (y : ι→ℝ) (A p : ℝ) (D : Tree n Y (n+1)) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),P.Origin bg y T φ d → ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.PivotGap bg T D i (T.overlap A p i δ)

theorem PivotGap.mono {e' : Filter β} (h : P.PivotGap bg T D i e) (he : e' ≤ e) :
    P.PivotGap bg T D i e' := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩

end Profile
end Hilbert16.Flags.Layout
