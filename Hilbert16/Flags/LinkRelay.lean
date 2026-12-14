module

public import Hilbert16.Flags.LinkTravels
public import Hilbert16.Flags.LinkPair

@[expose] public section

/-! Comparison endpoints and their intervening segment revisit earlier observations. -/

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

structure Relay (Z' : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (i : Fin (n+1)) (u w : β → X) (tag : β → α × ℂ) (e : Filter β) : Prop where
  pool : Tendsto (fun x => TracePoint.mk (u x) (w x) (tag x)) e ((Outward.together Z' E' G).pool i)
  pairs : ∀ side,L.SingleBorder y bg i side (map u e) → PairsAt (Outward.triple Z' E' G) i u w e

theorem Sourced.relay (H : 𝓢) (hret : P.Returned bg Z y A (p+1+1) Z' E' G)
    (h₁ : Carries Z A (p+1+1) i Λ) (h₂ : Carries Z A (p+1+1) (prev i) Λ)
    {γ : Type} {μ : Filter γ} {π : γ → β × ℂ} {u w : γ → X}
    (hπ : Tendsto π μ Λ) (ha : u =ᶠ[μ] 𝓤 ∘ π) (hb : w =ᶠ[μ] ℓ ∘ π) :
    Relay Z' E' G i u w (tag ∘ Prod.fst ∘ π) μ := by
  have he := discs.base.comp hπ
  have h₃ : i=0 → ¬ Tendsto (Z).anchor (discs m (R s)) l →
      Tendsto ((Z).margin 0 ∘ π) μ (𝓝 0) := by
    intro hi hn
    rw [sweep_margin]
    exact (H.margin hi (fun h => hn (h.comp discs.base))).comp he
  have hu : Carries Z A (p+1+1) i (map π μ) := fun δ hd => hπ.trans (h₁ δ hd)
  have hw : Carries Z A (p+1+1) (prev i) (map π μ) := fun δ hd => hπ.trans (h₂ δ hd)
  have hpool := hret.pool_map hu hw h₃ ha hb (he.eventually H.same)
  exact ⟨hpool,fun side ht => hret.pairs_map hu hw h₃ ha hb (((𝓣).rises i).comp hpool) ht⟩

structure PassageLink (P : Profile n ι) (Z' : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (i : Fin (n+1)) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ)
    (a b : β → X) (tag : β → α × ℂ) (e : Filter β) : Prop where
  upper : Tendsto (Prod.snd ∘ a) e (𝓝 (lift y))
  lower : Tendsto (Prod.snd ∘ b) e (𝓝 (lift y))
  roots : ∀ᶠ x in e,(D.centralBranch (i.val+1)).root (a x)=0 ∧ (D.centralBranch i.val).root (b x)=0
  tip : i=0 → ∀ᶠ x in e,L.Balanced bg (b x) ∧ P.solves 0 (b x)
  endpoint : Relay Z' E' G i a (fun x => P.swing L bg i v (b x) (stride F (a x) (b x))) tag e
  segment : i≠0 →
    let u := fun x : β × ℝ => P.upperAlong L bg i v F (a x.1) (b x.1) x.2
    let w := fun x : β × ℝ => P.lowerAlong L bg i v F (a x.1) (b x.1) x.2
    Relay Z' E' G i u w (tag ∘ Prod.fst) (zone e) ∧ L.Paired bg i (a ∘ Prod.fst) u (zone e) ∧
    (∀ A : X → X → Prop,(∀ {γ : Type} {μ : Filter γ} {c d : γ → X},
      L.ExponentialGap bg i c d μ → SideGrowth y i c μ → ∀ᶠ x in μ,A (c x) (d x)) →
        ∀ᶠ x in zone e,A (a x.1) (u x)) ∧
    (fun x => P.arc L bg (prev i) v (b x) 0) =ᶠ[e] b ∧
      ∀ᶠ x in zone e,∃ r,P.Capture L bg ((prev i).val+1)
        (shift v (lowerPoint (prev i) (b x.1)) (Complex.ofReal x.2*stride F (a x.1) (b x.1))) r

end Profile
end Hilbert16.Flags.Layout
