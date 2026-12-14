module

public import Hilbert16.Flags.JointDistance
public import Hilbert16.Flags.JointGap

@[expose] public section

/-! Comparing two roots across a transition. The common
trial input is the parameter selected on the higher layer. -/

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

local notation "𝒯" => (T.sweep bg v (R s))
local notation "V" => (fun x => height i (𝒩 i x))
local notation "j" => (prev i)

theorem Move.pick (hi : P.Move bg T v D F y i s e) {b : Fin (n+1)} :
    ∀ᶠ x in e,P.regained bg 𝒯 b (x,θ i x) = 𝒰 b x (θ i x) ∧
      P.regained bg 𝒯 i (x,θ i x) = 𝒩 i x := by
  have he (b : Fin (n+1)) (x : β) := congrFun (regained_disc (P:=P) (bg:=bg) (T:=T) (i:=b) v (R s)) (x,θ i x)
  filter_upwards [hi.lifted] with x hx
  exact ⟨(he b x).symm,(he i x).symm.trans hx.2.1⟩

theorem Move.jump (hi : P.Move bg T v D F y i s e) (hj : P.Move bg T v D F y j s e)
    (hp : P.PivotGap bg 𝒯 D i Λ) :
    ∃ t>0,∃ B,∀ᶠ x in e,‖θ i x - θ j x‖ + ‖(𝒰 j x (θ i x)).2-(𝒩 j x).2‖ ≤ Real.exp (B-t*V x) := by
  obtain ⟨K,hK,hk⟩ := hj.distance
  obtain ⟨_,_,hz⟩ := hi.distance
  obtain ⟨t,ht,B,hp⟩ := hp
  have hm := discs.select (hi.lifted.mono fun _ h => h.1)
  refine ⟨t,ht,K+B,?_⟩
  filter_upwards [hm.eventually hp,hi.pick (b:=j),hi.lifted,hk,hz] with x hp he hx hk hz
  change ‖𝓕 (P.regained bg 𝒯 i (x,θ i x))-𝒟 j (P.regained bg 𝒯 j (x,θ i x))‖ ≤
    Real.exp (B-t*height i (P.regained bg 𝒯 i (x,θ i x))) at hp
  rw [he.1,he.2,hz.1,zero_sub,norm_neg] at hp
  rw [add_sub_assoc,Real.exp_add]
  refine (hk.2 _ hx.1).trans (mul_le_mul ?_ hp (norm_nonneg _) (Real.exp_pos _).le)
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem Move.gap (hi : P.Move bg T v D F y i s e) (hg : P.Gap bg 𝒯 i Λ) :
    ∃ t>0,∃ B,∀ᶠ x in e,‖(𝒩 i x).2-(𝒰 j x (θ i x)).2‖ ≤ Real.exp (B-t*V x) := by
  obtain ⟨t,ht,B,hg⟩ := hg
  have hm := discs.select (hi.lifted.mono fun _ h => h.1)
  refine ⟨t,ht,B,?_⟩
  filter_upwards [hm.eventually hg,hi.pick (b:=j)] with x hg he
  simpa only [he.1,he.2] using hg

end Profile
end Hilbert16.Flags.Layout
