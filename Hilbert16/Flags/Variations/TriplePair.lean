module

public import Hilbert16.Flags.Variations.LinkedPair
public import Hilbert16.Flags.Variations.RayLinked
public import Hilbert16.Flags.Intrinsic.RegisterTriple

@[expose] public section

/-! The three pools preserve paired estimates on their
associated individual borders. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

variable {E : Set (TestPath.FixedSet L bg y)} {S : Set (Deck.SampleSet L bg y)}
  {G : Set (L.RaySet bg y)}

namespace RaySet
theorem Linked.paired {R : L.RaySet bg y} (h : R.Linked) (hi : i≠0) :
    L.Paired bg i (R.X (i.val+1)) (R.X i.val) (R.T.flank i 0) :=
  (show R.T.Linked bg R.X from h).paired R.hc R.hA R.hU (R.tests.trial i) hi
end RaySet

theorem Outward.triple_paired (hr : ∀ P ∈ E,P.Linked) (hg : ∀ P ∈ G,P.Linked) :
    (Outward.triple S E G).Linked := by
  refine Outward.testing_linked ?_ ?_
  · rintro i j (hj|⟨P,hp,k,hk,s,hs,_,rfl⟩)
    · exact Outward.inner_matched hr hj
    have he := Fin.ext hk
    subst k
    exact ⟨.rfl,fun hi => ((hg _ hp).paired hi).mono hs⟩
  rintro i hi e (he|⟨P,hp,rfl⟩)
  · exact Outward.mixed_paired hr hi e he
  exact (hg _ hp).paired hi

end Hilbert16.Flags.Layout

