module

public import Hilbert16.Flags.SeamState

@[expose] public section

/-! A measured pivot and its inherited fields extend the
ordinary state. A common scalar is chosen for every test
family and every finite jet order. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ

variable {n : ℕ} {f : Frame α} {L : Layout f l n}

variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ} 
variable {κ : Type} [Fintype κ] {g : α→ℂ × (ι→ℂ) → κ→ℂ} {y' : κ→ℝ}
open Layout.Deck

def inheritState (v : ι→ℝ) (F : α→E→ℂ) (g : α→E→κ→ℂ) (a : α) := g a ∘ next v F a

structure Extension (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α→E→ℂ) (c : ℝ)
    (g : α→E→κ→ℂ) (y' : κ→ℝ) (N : ℕ) : Prop where
  pivot : Pivot e y v F c
  scalar : Senses e y v F N
  fields : ∀ i,Senses e y v (project g i) N
  values : ∀ i,Tendsto (readField (project g i)) (e ×ˢ 𝓝 y) (𝓝 (y' i:ℂ))

omit [Fintype κ] in
lemma Extension.state (h : Extension e y v F c g y' N) : State e y (inheritState v F g) y' N :=
  ⟨fun i => h.pivot.inherit (h.fields i).regular,fun i => h.pivot.observes_inherit h.scalar (h.fields i) (h.values i)⟩

def extra (v : ι→ℝ) (F : α→E→ℂ) (g : α→E→κ→ℂ) (a : α) (w : E) (j : Option κ) :=
  j.elim (root v F a w) (inheritState v F g a w)

lemma Extension.extra (h : Extension e y v F c g y' N) :
    State e y (RealProfile.extra v F g) (fun j => j.elim 0 y') N := by
  constructor
  · rintro (_|i)
    · exact h.pivot.realField
    exact h.state.field i
  rintro (_|i)
  · exact h.pivot.observes h.scalar
  exact h.state.quiet i

structure Preparation (L : Layout f l n) (B : ℝ) (y v : ι→ℝ) (F : α→E→ℂ) (c : ℝ)
    (g : α→E→κ→ℂ) (y' : κ→ℝ) : Prop where
  value : Measured L B y F 0 0
  speed : Measured L B y (fun a => partialSlot v (F a)) c 0
  unit : c ≠ 0
  values : ∀ i,Measured L B y (project g i) (y' i) 0
  scalar : ∀ N,Readable L B y v F N
  fields : ∀ i N,Readable L B y v (project g i) N

variable [l.NeBot] (h : Preparation L B y v F c g y')
include h
theorem Preparation.extensions (N : ℕ) : Extension (moving l B) y v F c g y' N ∧
    ∀ᶠ a in l,Extension (fixed a) y v F c g y' N := by
  have hp := (h.scalar N).both
  have he := h.value.both
  have ht := h.speed.both
  have hs i := (h.fields i N).both
  have hu i := (h.values i).both
  refine ⟨⟨⟨hp.1.regular,Observes.value he.1,Observes.value ht.1,h.unit⟩,hp.1,fun i => (hs i).1,fun i => Observes.value (hu i).1⟩,?_⟩
  filter_upwards [hp.2,he.2,ht.2,eventually_all.mpr (fun i => (hs i).2),eventually_all.mpr (fun i => (hu i).2)]
    with x hp he ht hs hu
  exact ⟨⟨hp.regular,he.value,ht.value,h.unit⟩,hp,hs,fun j => Observes.value (hu j)⟩

variable (ha : Tendsto a m l)
include ha
theorem Preparation.seam (hp : SeamJets m B y φ) :
    SeamJets m B y' (state (inheritState v F g) a φ) :=
  State.seam (fun N => (h.extensions N).1.state) ha hp

theorem Preparation.rays (hp : ∀ᶠ x in m,RayJets y (φ x) N) :
    ∀ᶠ x in m,RayJets y' (state (inheritState v F g) a φ x) N :=
  State.rays ((h.extensions N).2.mono fun _ he => he.state) ha hp

end Hilbert16.Flags.RealProfile


