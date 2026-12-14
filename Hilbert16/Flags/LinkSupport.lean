module

public import Hilbert16.Flags.LinkVisit
public import Hilbert16.Flags.LinkCollect

@[expose] public section

/-! A single accuracy threshold at each width suffices for the inward and outward comparisons. -/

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
local notation "τ" => (fun x : β × ℝ => θ (prev i) (Prod.fst x) + Complex.ofReal (Prod.snd x)*Δ (Prod.fst x))
local notation "𝓑" => lift y
variable {tag : β → α × ℂ}
local notation "𝒑" => (fun x : β × ℝ => P.upperAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "𝒒" => (fun x : β × ℝ => P.lowerAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "ℰ" => (fun x => P.swing L bg i v (b x) (Δ x))
local notation "𝓕₀" => (fun x => (x,θ i x))
local notation "𝓕₁" => (fun x : β × ℝ => (Prod.fst x,τ x))
local notation "ℓ" => (P.lowerAt bg Z i)
local notation "𝓤" => (P.regained bg Z i)
local notation "𝓢" => (Sourced Q bg y A p k W i a b tag e T φ)
variable [l.NeBot] {Z' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
    {G : Set (L.RaySet bg y)}
local notation "𝓡" => (Outward.triple Z' E' G)
local notation "𝓣" => (Outward.together Z' E' G)
local notation "𝓜" => (TracePoint n Y (α × ℂ))
attribute [local irreducible] sampleBorder

def SupportsLinks (P : Profile n ι) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ)
    (Z' : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (G : Set (L.RaySet bg y))
    (M : ℝ) (t : PanelGate l) :=
  ∀ A B p d k,2≤p → t.Enables A B p d k → M≤A ∧ P.LinkOrder v D F Z' E' G A B p k (t.anchors A B p)

variable {t : PanelGate l} (hT : P.SupportsLinks v D F Z' E' G M t)
    (hp : P.OrdinaryReady (lift y)) (hq : (P.step v D).OrdinaryReady (lift y))
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hs : P.Safety C) (hv : P.Limited C v) (hsub : (Outward.triple Z' E' G).Fewer C)
    (hc : L.FreezeContext M y bg)
include hT hp hq hf hs hv hsub hc

theorem SourcedAt.link (h : (Q).SourcedAt L bg y t i a b tag e) :
    P.PassageLink Z' E' G i v D F a b tag e := by
  obtain ⟨A,B,p,d,k,hp',he,m,T,φ,h⟩ := h
  obtain ⟨hA,hS⟩ := hT A B p d k hp' he
  exact hS.visit h hp hq hf hs hv hsub hc hA hp'

variable {Z₁ : Set (Deck.SampleSet L bg y)} {E₁ : Set (TestPath.FixedSet L bg y)} {G₁ : Set (L.RaySet bg y)}

theorem SourceSet.links (h : (Q).SourceSet Z₁ E₁ G₁ t) (i : Fin (n+1)) (j : Junction n Y)
    (hj : j ∈ (Outward.triple Z₁ E₁ G₁).edge i.val) :
    ∃ tr,P.PassageLink Z' E' G i v D F j.before j.after tr j.l := by
  rcases hj.1 with hi|⟨k,hk,hp'⟩
  · obtain ⟨tag',hτ⟩ := h.inner i _ hi
    exact ⟨tag',hτ.link hT hp hq hf hs hv hsub hc⟩
  have he := Fin.ext hk
  subst k
  exact PassageLink.projected (fun s ht => (h.pool _ s ht).link hT hp hq hf hs hv hsub hc) hc hp'

end Profile
end Hilbert16.Flags.Layout
