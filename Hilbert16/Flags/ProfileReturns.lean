module

public import Hilbert16.Flags.FibreEmbed
public import Hilbert16.Flags.Intrinsic.RegisterTriple
public import Hilbert16.Flags.Intrinsic.SightRestriction
public import Hilbert16.Flags.Variations.OrdinaryRoot

@[expose] public section

/-! The registration of independent inputs at one active level
and at the interface between consecutive levels. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => Complex.re ∘ z
local notation "w" => TargetFamily.ord X

variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}

variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
local notation "C" => Outward.triple S E H
local notation "G" => Outward.together S E H


def lowerAt (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (X : L.TargetFamily μ B («Y»:=Y)) (i : Fin (n+1)) :=
  if i=0 then bottom X bg (P.ordinary L bg) else P.regained bg X (prev i)

def recordAt (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (X : L.TargetFamily μ B («Y»:=Y)) (i : Fin (n+1))
    (x : γ) : TracePoint n Y (α × ℂ) := ⟨P.regained bg X i x,P.lowerAt bg X i x,(X.anchor x,X.place x)⟩

def jointAt (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (X : L.TargetFamily μ B («Y»:=Y)) (i : Fin (n+1))
    (s : Filter γ) (hr : Tendsto (Complex.re ∘ coord i ∘ P.regained bg X i) s atTop) : Junction n Y :=
  ⟨γ,s,coord i ∘ P.regained bg X i,hr,P.regained bg X i,P.lowerAt bg X i⟩

structure Returned (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (X : L.TargetFamily μ B («Y»:=Y))
    (y : ι→ℝ) (A p : ℝ) (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (H : Set (L.RaySet bg y)) : Prop where
  sights : ∀ i,∃ ξ ∈ (Outward.triple S E H).active i,∀ᶠ η in 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),
    map (fun x => (P.regained bg X i x,X.place x)) (X.part A p i δ) ≤ ξ.inputs η
  pool : ∀ {i s},Carries X A p i s → Carries X A p (prev i) s →
    (i=0 → ¬ Tendsto X.anchor μ l → Tendsto (X.margin 0) s (𝓝 0)) → Tendsto (P.recordAt bg X i) s ((Outward.together S E H).pool i)
  edge : ∀ {i s},Carries X A p i s → Carries X A p (prev i) s →
    (i=0 → ¬ Tendsto X.anchor μ l → Tendsto (X.margin 0) s (𝓝 0)) → ∀ hr,L.SingleBorder y bg i false (map (P.regained bg X i) s) →
    ∃ j ∈ (Outward.triple S E H).edge i.val,(P.jointAt bg X i s hr).Refines j

def Returns (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ) (B A p : ℝ) (d : ℕ)
    (W : Set α) (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (H : Set (L.RaySet bg y)) :=
  ∀ {γ : Type} {μ : Filter γ} [μ.NeBot] {X : L.TargetFamily μ B («Y»:=Y)} {φ : γ→ℂ→Y},
    P.Landing bg y X φ d → (∀ᶠ x in μ,X.anchor x∈W) → P.Returned bg X y A p S E H

lemma Returned.sight (h : P.Returned bg X y A p S E H) (hs : Carries X A p i s) :
    ∃ ξ ∈ (Outward.triple S E H).active i,∀ᶠ η in 𝓝[>] (0:ℝ),map (fun x => (P.regained bg X i x,X.place x)) s ≤ ξ.inputs η := by
  obtain ⟨ξ,hξ,h₀⟩ := h.sights i
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [h₀] with η hη
  obtain ⟨δ,hδ,hh⟩ := (eventually_mem_nhdsWithin.and hη).exists
  exact (map_mono (hs δ hδ)).trans hh

end Hilbert16.Flags.Layout.Profile


