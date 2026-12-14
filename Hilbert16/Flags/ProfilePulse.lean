module

public import Hilbert16.Flags.ProfileGrid
public import Hilbert16.Flags.OriginSelection

@[expose] public section

/-! Realization of centred excursions and their endpoints
on both consecutive levels by a single previous-profile trial. -/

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

variable {j : Fin (n+1)} {a b : ℂ}
local notation "W" => (fun x => stride F (𝒩 i x) (𝒩 j x))

def Pulse (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (v : Y) (D : Tree n Y (n+1))
    (F : Y →L[ℂ] ℂ) (i : Fin (n+1)) (s : ℕ) (x : β) :=
  P.Lifted bg T v D F i s x ∧ P.Grid L bg v i (proposed bg T x) (T.heightPow s x)

local notation "Z" => (T.sweep bg v (R s))

theorem Pulse.motion {x : β} (hj : P.Pulse bg T v D F j s x) (ht : ‖θ j x+a‖ ≤ R s x) :
    P.arc L bg j v (𝒩 j x) a = P.regained bg Z j (x,θ j x+a) ∧
      ∃ r,P.Capture L bg (j.val+1) (shift v (lowerPoint j (𝒩 j x)) a) r := by
  obtain ⟨he,hr⟩ := hj.1.slide hj.2 a ht
  exact ⟨he.trans (congrFun (regained_disc v (R s)) (x,θ j x+a)),hr⟩

theorem Pulse.initial {x : β} (hj : P.Pulse bg T v D F j s x) :
    P.arc L bg j v (𝒩 j x) 0 = 𝒩 j x := by
  have hm := hj.1.slide hj.2 0 (by simpa only [add_zero] using hj.1.1)
  rw [hm.1,add_zero]
  exact hj.1.2.1

theorem Pulse.endpoint {x : β} (hi : P.Pulse bg T v D F i s x) (hj : P.Pulse bg T v D F j s x) :
    𝒩 i x = P.regained bg Z i (x,θ i x) ∧
      P.arc L bg j v (𝒩 j x) (W x) = P.regained bg Z j (x,θ i x) := by
  have he : θ j x + W x = θ i x := by change θ j x + stride F (𝒩 i x) (𝒩 j x) = _;rw [stride_chosen];abel
  have hu := hj.motion (a:=W x) (by rw [he];exact hi.1.1)
  rw [he] at hu
  exact ⟨hi.1.2.1.symm.trans (congrFun (regained_disc v (R s)) (x,θ i x)),hu.1⟩

theorem Pulse.of_trial (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrd : r < d) (hsd : s < d)
    (ha : ∀ᶠ x in e,(P.step v D).Accurate bg T i k d x)
    (hr : ∀ᶠ x in Λ,P.Accurate bg Z i r (r+1) x) :
    ∀ᶠ x in e,P.Pulse bg T v D F i s x := by
  have hc := accurate_disc hr
  filter_upwards [ha,discs.every.mp hc,height_take hh hsd ‖F‖,height_take hh hrd (1+‖F‖*‖v‖),
    Grid.of_accurate hh (Nat.lt_succ_self r) hr] with x ha hc hu hv hg
  exact ⟨lift_at hF ha hc hu hv,hg⟩

end Profile
end Hilbert16.Flags.Layout
