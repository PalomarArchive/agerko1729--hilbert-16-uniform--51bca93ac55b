module

public import Hilbert16.Flags.OutwardPool
public import Hilbert16.Flags.Intrinsic.RegisterFixed
public import Hilbert16.Flags.Intrinsic.RegisterDeck

@[expose] public section

/-! The outer tests run over raw moving inputs and over
single fixed paths. Both retain their anchor and parameter. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => TracePoint n (ι → ℂ) H
attribute [local irreducible] sampleBorder
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "Φ" => Traced i (ι→ℂ) (α × ℂ)

namespace TestPath.FixedSet
variable (P : TestPath.FixedSet L bg y)
def OwnPhase := ∀ i,P.phases i =ᶠ[P.T.moving.flank i 0] coord i ∘ P.inputs (i.val+1)

def trace (i : Fin (n+1)) (h : P.T.moving.SidePhase P.phases) (hp : P.OwnPhase) : Traced i Y (α × ℂ) :=
  ⟨⟨ℝ × ℂ,P.T.moving.flank i 0,P.phases i,h.large i 0,P.inputs (i.val+1),P.inputs i.val⟩,
    fun x => (P.a,x.2),hp i⟩
end TestPath.FixedSet

namespace Deck.SampleSet
variable (P : Deck.SampleSet L bg y)
def trace (i : Fin (n+1)) (s : Filter (P.β × ℂ)) (hs : Tendsto (re ∘ coord i ∘ P.D.raw bg i) s atTop) :
    Traced i Y (α × ℂ) :=
  ⟨P.D.junction bg P.base i s hs,fun x => (P.D.a x.1,x.2),.rfl⟩
end Deck.SampleSet

namespace Outward
variable (S E)
def samples (i : Fin (n+1)) : Set (Traced i Y (α × ℂ)) :=
  {e | ∃ P ∈ S,∃ s hs,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) ∧ e=P.trace i s hs} ∪
  {e | ∃ P ∈ E,∃ h hp,e=P.trace i h hp}

def mixed : L.Outward bg y := collect (samples S E)
def mixedRegister [l.NeBot] := (mixed S E).register (Deck.SampleSet.register S (TestPath.FixedSet.register E))

variable {S E} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
theorem mixed_mono [l.NeBot] (hs : S' ⊆ S) (he : E' ⊆ E) : (mixedRegister S' E').Fewer (mixedRegister S E) := by
  have h : ∀ i,samples S' E' i ⊆ samples S E i := by
    rintro i e (⟨P,hp,h⟩|⟨P,hp,h⟩)
    · exact .inl ⟨P,hs hp,h⟩
    exact .inr ⟨P,he hp,h⟩
  exact fewer (S:=mixed S E) (R:=mixed S' E') (collect_mono L bg y (samples S E) h)
    (Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he))

end Outward
end Hilbert16.Flags.Layout


