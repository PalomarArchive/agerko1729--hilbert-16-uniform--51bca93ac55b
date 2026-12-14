module

public import Hilbert16.Flags.PulseChord
public import Hilbert16.Flags.Variations.GridMove

@[expose] public section

/-! At the terminal layer the scalar shift and the ordinary projection commute up to a change in the previous implicit variables. -/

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

theorem Landing.tip_solves (ht : P.Landing bg y T φ d) (hp : P.OrdinaryReady 𝓑)
    (he : e ≤ m) (hb : b =ᶠ[e] P.lowerAt bg T 0) :
    ∀ᶠ x in e,L.Balanced bg (b x) ∧ P.solves 0 (b x) := by
  obtain ⟨_,hr⟩ := ht.seed.recedes
  have hu : Tendsto T.ord e (𝓝 𝓑) := hr.target_limit.mono_left he
  simp only [lowerAt,↓reduceIte] at hb
  filter_upwards [hb,hu.eventually (hp.near (L:=L) (bg:=bg))] with x hx hr
  rw [hx]
  refine ⟨L.joint_balanced _ _ _,?_⟩
  exact (hp.same (x:=point L bg (0,T.ord x) (P.ordinary L bg (T.ord x))) (x':=bottom T bg (P.ordinary L bg) x) rfl).mp hr.2

theorem Landing.tip_transfer (ht : (Q).Landing bg y T φ d) (hp : P.OrdinaryReady 𝓑)
    (hq : (Q).OrdinaryReady 𝓑) (hf : ∀ w ∈ (Q).offsets,w-F w • v ∈ P.offsets)
    (he : e ≤ m) (ha : a =ᶠ[e] 𝒩 0) (hb : b =ᶠ[e] (Q).lowerAt bg T 0)
    (hu : Tendsto (Prod.snd ∘ a) e (𝓝 𝓑)) :
    (fun x => P.swing L bg 0 v (b x) (Δ x)) =ᶠ[e]
      fun x => P.lowerAt bg Z 0 (x,θ 0 x) := by
  obtain ⟨_,hr⟩ := ht.seed.recedes
  have hz : Tendsto T.ord e (𝓝 𝓑) := hr.target_limit.mono_left he
  have hc := (hq.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp hz
  rw [hq.value] at hc
  have hr := hp.stride (L:=L) (bg:=bg) hf hz hc hu
    ((hz.eventually (hq.near (L:=L) (bg:=bg))).mono fun _ h => h.1)
  simp only [lowerAt,swing,↓reduceIte] at hb ⊢
  filter_upwards [ha,hb,hr] with x ha hb hr
  rw [hb,bottom,tipArc,point,L.joint_rebuild,hp.restore_eq]
  change L.jointPoint bg (T.anchor x) (T.place x,P.ordinary L bg
    ((Q).ordinary L bg (T.ord x) + F ((a x).2-(Q).ordinary L bg (T.ord x)) • v)) = _
  simp only [comp_apply] at hr
  rw [←hr,ha];rfl

end Profile
end Hilbert16.Flags.Layout
