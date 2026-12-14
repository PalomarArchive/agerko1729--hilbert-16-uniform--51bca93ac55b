module

public import Hilbert16.Flags.PulseChord
public import Hilbert16.Flags.Variations.GridStroke

@[expose] public section

/-! A bound on the displacement of the upper solution along the entire chord. -/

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
open TrialSegment
variable {a b : β → Point n (ι→ℂ)} {W : Set α} {C : L.Register bg y}
local notation "Q" => (P.step v D)
local notation "Z" => (T.sweep bg v (R s))
local notation "𝒲" => TrialSegment.zone e
local notation "ℋ" => (height i ∘ a)
local notation "Δ" => (fun x => stride F (a x) (b x))
local notation "τ" => (fun x : β × ℝ => θ (prev i) (Prod.fst x) + (Prod.snd x:ℂ)*Δ (Prod.fst x))
local notation "𝓑" => lift y

def upperAlong (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (v : Y) (F : Y →L[ℂ] ℂ) (a b : X) (t : ℝ) :=
  P.arc L bg i v a (((t:ℂ)-1)*stride F a b)

def lowerAlong (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (v : Y) (F : Y →L[ℂ] ℂ) (a b : X) (t : ℝ) :=
  P.swing L bg i v b ((t:ℂ)*stride F a b)

theorem Grid.lipschitz (hg : ∀ᶠ x in e,P.Grid L bg v i (𝒂 x) (R s x))
    (hs : P.Safety C) (hv : P.Limited C v) (hz : Seen C i (P.regained bg Z i) (Z).place Λ) :
    ∃ H ≥ (0:ℝ),∀ᶠ x in e,∀ t w,‖t‖ ≤ R s x → ‖w‖ ≤ R s x →
      ‖(𝒰 i x w).2-(𝒰 i x t).2‖ ≤ H*‖w-t‖ := by
  have hr : P.Captured L bg i v 𝒂 Λ := by
    filter_upwards [discs.base.eventually hg,discs.width] with x hx hw
    obtain ⟨r,_,_,h⟩ := hx
    exact ⟨r,(h x.2 hw).1⟩
  rw [← regained_disc] at hz
  obtain ⟨⟨J,hJ⟩,hK,c,hc,hc'⟩ := hz.inspect hs hv
  exact ⟨2*(c+1),by positivity,hr.lipschitz (hr.healthy hJ hK) hJ hK hc hc'⟩

theorem Pulse.distance {x : β} {j : Fin (n+1)} (hi : P.Pulse bg T v D F i s x)
    (hj : P.Pulse bg T v D F j s x) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ t w,‖t‖ ≤ R s x → ‖w‖ ≤ R s x → ‖(𝒰 i x w).2-(𝒰 i x t).2‖ ≤ H*‖w-t‖)
    {t : ℝ} (ht : t∈Icc 0 1) :
    ‖(P.upperAlong L bg i v F (𝒩 i x) (𝒩 j x) t).2-(𝒩 i x).2‖ ≤
      H*‖F‖*‖(𝒩 j x).2-(𝒩 i x).2‖ := by
  let z := stride F (𝒩 i x) (𝒩 j x)
  let a := θ j x + (t:ℂ)*z
  have h₁ : (𝒰 i x a) = P.upperAlong L bg i v F (𝒩 i x) (𝒩 j x) t :=
    (congrFun (regained_disc v (R s)) (x,a)).trans (hi.chord hj ht).1.1.symm
  have he : a-θ i x = ((t:ℂ)-1)*z := by unfold a z;rw [stride_chosen];ring
  have hb : ‖(t:ℂ)-1‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have hv : ‖a-θ i x‖ ≤ ‖z‖ := by rw [he,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hh := hh (θ i x) a hi.1.1 (hi.blend hj ht)
  have h₂ : 𝒰 i x (θ i x) = 𝒩 i x := hi.1.2.1
  rw [h₁,h₂] at hh
  rw [mul_assoc,norm_sub_rev (𝒩 j x).2 (𝒩 i x).2]
  exact hh.trans (mul_le_mul_of_nonneg_left (hv.trans (F.le_opNorm _)) hH)

end Profile
end Hilbert16.Flags.Layout
