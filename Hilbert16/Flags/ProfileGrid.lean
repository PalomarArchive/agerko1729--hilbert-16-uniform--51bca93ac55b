module

public import Hilbert16.Flags.ProfileChain
public import Hilbert16.Flags.ProfileLink

@[expose] public section

/-! A uniform disc on which the canonical solve on a
lower region can be re-centred at its own previously selected value. -/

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

def Grid (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (v : Y) (i : Fin (n+1)) (u : X) (K : ℝ) :=
  ∃ r e,4*e ≤ r ∧ ∀ d,‖d‖ ≤ K → P.SafeShift L bg i v u r e d

theorem Grid.slide {K : ℝ} (h : P.Grid L bg v i u K) {a b : ℂ} (ha : ‖a‖ ≤ K) (hb : ‖a+b‖ ≤ K) :
    P.arc L bg i v (P.arc L bg i v u a) b = P.arc L bg i v u (a+b) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (P.arc L bg i v u a)) b) r := by
  obtain ⟨r,e,he,h⟩ := h
  obtain ⟨hc,hd⟩ := (h a ha).change (h (a+b) hb) he
  exact ⟨hc,_,hd⟩

theorem accurate_shift {x : β × ℂ} (h : P.Accurate bg (T.sweep bg v (R s)) i r k x) :
    P.SafeShift L bg i v (𝒂 x.1) (R r x.1) (R k x.1) x.2 := by
  have ha := joint_shift (L:=L) (bg:=bg) (i:=i) (T.anchor x.1) (T.place x.1) (T.ord x.1) v x.2
  refine ⟨ha.capture h.1,?_⟩
  rw [proposed,←ha.restore];exact h.2

theorem Grid.of_accurate (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrk : r < k)
    (hr : ∀ᶠ x in Λ,P.Accurate bg (T.sweep bg v (R s)) i r k x) :
    ∀ᶠ x in e,P.Grid L bg v i (𝒂 x) (R s x) := by
  filter_upwards [discs.every.mp hr,height_take hh hrk 4] with x hx hr
  exact ⟨_,_,hr,fun w hw => accurate_shift (hx w hw)⟩

theorem stride_chosen (i j : Fin (n+1)) (x : β) :
    stride F (𝒩 i x) (𝒩 j x) = θ i x - θ j x := by
  unfold stride chosen
  rw [← map_sub,sub_sub_sub_cancel_right]

theorem Lifted.slide {x : β} (hi : P.Lifted bg T v D F i s x)
    (h : P.Grid L bg v i (𝒂 x) (R s x)) (w : ℂ) (hw : ‖θ i x+w‖ ≤ R s x) :
    P.arc L bg i v (𝒩 i x) w = 𝒰 i x (θ i x+w) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (𝒩 i x)) w) r := by
  have he := h.slide hi.1 hw
  rw [hi.2.1] at he
  exact he

end Profile
end Hilbert16.Flags.Layout
