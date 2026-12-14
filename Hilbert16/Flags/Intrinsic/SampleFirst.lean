module

public import Hilbert16.Flags.Intrinsic.RegisterFixed
public import Hilbert16.Flags.Intrinsic.RegisterDeck
public import Hilbert16.Flags.Intrinsic.RegisterRestriction

@[expose] public section

/-! Criterion for initial registration. In the affine chart,
the same physical point is used at all the consecutive interfaces. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {M : ℝ}
attribute [local irreducible] sampleBorder

namespace TestPath.FixedSet

def Same (P : FixedSet L bg y) :=
  ∀ i : Fin (n+1),P.inputs i.val =ᶠ[P.T.moving.narrow i 0] P.inputs (i.val+1) ∧
    P.phases i =ᶠ[P.T.moving.narrow i 0] coord i ∘ P.inputs (i.val+1)

theorem first [l.NeBot] {S : Set (FixedSet L bg y)} (hs : ∀ P ∈ S,M ≤ P.A ∧ P.Same) :
    (register S).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ ⟨P,hp,rfl⟩ F ⟨v,hv⟩
    exact ((P.hv i).freezes P.hc P.hA P.hU (hv P.A (hs P hp).1)).mono fun _ he => ⟨v,he⟩
  rintro q _ ⟨P,hp,i,hi,rfl⟩
  exact ⟨i,hi,((hs P hp).2 i).1,((hs P hp).2 i).2,false,(P.hv i).narrow P.hc P.hU⟩

end TestPath.FixedSet

namespace Deck.SampleSet

def Same (P : SampleSet L bg y) :=
  ∀ i s,P.D.Inward bg y P.B P.A P.p i s → P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i

theorem first [l.NeBot] {S : Set (SampleSet L bg y)} {E : L.Register bg y}
    (he : E.Fewer (Register.first L M bg y)) (hs : ∀ P ∈ S,M ≤ P.A ∧ P.Same) :
    (register S E).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ (hx|⟨P,hp,rfl⟩)
    · exact he.1 _ hx
    rintro F ⟨v,hv⟩
    exact (P.H.freezes (hv P.A (hs P hp).1)).mono fun _ h => ⟨v,h⟩
  rintro q _ (hx|⟨P,hp,i,hi,s,hz,ht,rfl⟩)
  · exact he.2 _ hx
  exact ⟨i,hi,(hs P hp).2 i s ht,.rfl,false,ht.2⟩

end Deck.SampleSet
end Hilbert16.Flags.Layout
