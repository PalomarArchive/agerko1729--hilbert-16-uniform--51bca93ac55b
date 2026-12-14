module

public import Hilbert16.Flags.JointSearch
public import Hilbert16.Flags.JointAxis
public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! The two pieces of the trial estimate cover the full region. -/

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


local notation "Λ" => (discs e (R s))
local notation "𝒯" => (T.sweep bg v (R s))

theorem accurate_region (hrs : r < s) (hd : s+1 < d) (hk : k < d)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hw : P.Inspected bg 𝒯 i v D y Λ)
    (hr : ∀ᶠ x in Λ,P.Accurate bg 𝒯 i r 0 x)
    (hu : P.Inspected bg T i v D y e)
    {r' : ℕ} (ha : ∀ᶠ x in e,P.Accurate bg T i r' d x)
    (hz : ∀ᶠ x in e,‖𝓕 (𝒃 x)‖ ≤ R d x) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i (s+1) k x := by
  let E := {x | (T.place x).im = 0}
  have h₁ : ∀ᶠ x in e ⊓ 𝓟 E,(P.step v D).Accurate bg T i (s+1) k x :=
    accurate_axis (hu.mono inf_le_left) (ha.filter_mono inf_le_left) (hz.filter_mono inf_le_left)
      (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  have h₂ : ∀ᶠ x in e ⊓ 𝓟 Eᶜ,(P.step v D).Accurate bg T i (s+1) k x :=
    accurate_search hrs hd hk (hh.mono_left inf_le_left)
      (eventually_inf_principal.mpr (.of_forall fun _ h => h))
      (hw.mono (discs.mono_base inf_le_left)) (hr.filter_mono (discs.mono_base inf_le_left))
      (ha.filter_mono inf_le_left) (hz.filter_mono inf_le_left)
  filter_upwards [eventually_inf_principal.mp h₁,eventually_inf_principal.mp h₂] with x h₁ h₂
  by_cases he : x ∈ E
  · exact h₁ he
  · exact h₂ he

end Profile
end Hilbert16.Flags.Layout
