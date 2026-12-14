module

public import Hilbert16.Flags.JointCombine

@[expose] public section

/-! Recover the scalar parameter of a simultaneous root by
a bounded projection of its displacement. This construction works
on every layer with the same projection. -/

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
local notation "Λ" => (discs e (R s))
local notation "𝒯" => (T.sweep bg v (R s))

def chosen (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (F : Y →L[ℂ] ℂ) (i : Fin (n+1)) (x : β) :=
  F ((P.regained bg T i x).2-T.ord x)

local notation "θ" => (chosen (P.step v D) bg T F i)
local notation "𝒩" => (regained (P.step v D) bg T i)
local notation "𝒦" => pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))

def Lifted (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (v : Y) (D : Tree n Y (n+1))
    (F : Y →L[ℂ] ℂ) (i : Fin (n+1)) (s : ℕ) (x : β) :=
  let t := (P.step v D).chosen bg T F i x
  ‖t‖ ≤ T.heightPow s x ∧ P.arc L bg i v (proposed bg T x) t = (P.step v D).regained bg T i x ∧
    pivot L bg (i.val+1) D v (P.restore L bg (i.val+1)) (lowerPoint i (proposed bg T x),t) = 0

theorem lift_at {x : β}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (ha : (P.step v D).Accurate bg T i k d x)
    (hr : ∀ w,‖w‖ ≤ R s x → P.Capture L bg (i.val+1) (shift v (lowerPoint i (𝒂 x)) w) (R r x))
    (ht : ‖F‖ * R d x ≤ R s x) (hb : (1+‖F‖*‖v‖)*R d x ≤ R r x) :
    P.Lifted bg T v D F i s x := by
  let u := lowerPoint i (𝒂 x)
  let b := (𝒩 x).2
  have hd : ‖θ x‖ ≤ ‖F‖ * R d x :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha.2 (norm_nonneg _))
  have hi := ha.1.here
  have hx : b-(shift v u (θ x)).2 = b-T.ord x-θ x • v := by change b - (_+_) = _;rw [sub_add_eq_sub_sub];rfl
  have hp : P.Root L bg (i.val+1) (shift v u (θ x)) b := by
    constructor
    · rw [hx]
      exact hF _ hi.1
    · exact hi.2.1
  have hc : ‖b-(shift v u (θ x)).2‖ ≤ R r x := by
    rw [hx]
    apply (norm_sub_le ..).trans
    rw [norm_smul]
    calc
      _ ≤ R d x + (‖F‖ * R d x)*‖v‖ := add_le_add ha.2 (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
      _ = (1+‖F‖*‖v‖)*R d x := by ring
      _ ≤ _ := hb
  have he := ((hr _ (hd.trans ht)).unique.self_of_nhds _ hc hp).symm
  refine ⟨hd.trans ht,?_,?_⟩
  · rw [arc,he]
    exact L.joint_rebuild ..
  · change 𝓕 (point L bg u (P.restore L bg (i.val+1) (shift v u (θ x)))) = 0
    rw [he]
    exact hi.2.2

end Profile
end Hilbert16.Flags.Layout
