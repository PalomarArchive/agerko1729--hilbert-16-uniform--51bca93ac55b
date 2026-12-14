module

public import Hilbert16.Flags.Intrinsic.Readiness
public import Hilbert16.Flags.SeamReady

@[expose] public section

/-! Returning arbitrary input sequences on a prepared triangular profile. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "b" => P.ordinary L bg
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

variable {t : PanelGate l} {hU : 2≤U}
local notation "G₀" => rawGate L bg y P g b
local notation "V" => rawTriple L bg y P g b
local notation "samples" => GateRegister.samples G₀ t
local notation "singles" => GateRegister.individuals G₀ t
local notation "groups" => GateTriple.groups V t
local notation "profiles" => Accepts L bg P g b y y samples singles
attribute [local irreducible] Layout.sampleBorder

variable {u' : ℝ} {U₁ : ι→ℂ}

variable (h : Readiness L bg y P g M) (t)
include h

omit [l.NeBot] in
lemma Readiness.packet : Ready L bg P g b y M :=
  ⟨h.context,h.sectionAt,h.prepared,h.reflects,rfl,h.ready.analytic,h.ready.value,h.symm⟩

theorem Readiness.returns (B u : ℝ) (hu : 2≤u) :
    ∀ᶠ A in atTop,∃ d>0,∃ W' ∈ l,
      (∀ a ∈ W',∃ F' ∈ groups,F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y b u d F') ∧
      P.Returns L bg y B A u d W' samples singles groups := by
  exact h.packet.registrations t B u hu

end Hilbert16.Flags.RealProfile
