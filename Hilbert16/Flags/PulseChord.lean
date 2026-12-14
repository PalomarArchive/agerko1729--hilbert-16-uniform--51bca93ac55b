module

public import Hilbert16.Flags.ProfilePulse

@[expose] public section

/-! On the scalar chord between two layers, both restorations use one independent input. -/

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

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))

variable {j : Fin (n+1)} {x : β} {a : ℝ}
local notation "Δ" => stride F (𝒩 i x) (𝒩 j x)
local notation "τ" => (θ j x + (a:ℂ)*Δ)
local notation "Z" => (T.sweep bg v (R s))

theorem Pulse.blend (hi : P.Pulse bg T v D F i s x) (hj : P.Pulse bg T v D F j s x)
    (ha : a ∈ Icc 0 1) : ‖τ‖ ≤ R s x := by
  have he : τ = (1-a) • θ j x + a • θ i x := by
    rw [stride_chosen,Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  calc
    _ ≤ ‖(1-a) • θ j x‖ + ‖a • θ i x‖ := norm_add_le _ _
    _ = (1-a)*‖θ j x‖ + a*‖θ i x‖ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2),Real.norm_of_nonneg ha.1]
    _ ≤ (1-a)*R s x + a*R s x :=
      add_le_add (mul_le_mul_of_nonneg_left hj.1.1 (sub_nonneg.mpr ha.2))
        (mul_le_mul_of_nonneg_left hi.1.1 ha.1)
    _ = _ := by ring

theorem Pulse.chord (hi : P.Pulse bg T v D F i s x) (hj : P.Pulse bg T v D F j s x)
    (ha : a ∈ Icc 0 1) :
    let t := ((a:ℂ)-1)*Δ
    let u := (a:ℂ)*Δ
    (P.arc L bg i v (𝒩 i x) t = P.regained bg Z i (x,τ) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (𝒩 i x)) t) r) ∧
    (P.arc L bg j v (𝒩 j x) u = P.regained bg Z j (x,τ) ∧
      ∃ r,P.Capture L bg (j.val+1) (shift v (lowerPoint j (𝒩 j x)) u) r) := by
  have hb := hi.blend hj ha
  have he : θ i x+((a:ℂ)-1)*Δ = τ := by rw [stride_chosen];ring
  have hh := hi.motion (a:=((a:ℂ)-1)*Δ) (by rw [he];exact hb)
  rw [he] at hh
  exact ⟨hh,hj.motion hb⟩

end Profile
end Hilbert16.Flags.Layout
