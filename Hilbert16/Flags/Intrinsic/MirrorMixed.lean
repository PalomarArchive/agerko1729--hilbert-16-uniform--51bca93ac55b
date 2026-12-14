module

public import Hilbert16.Flags.Intrinsic.MirrorFixed
public import Hilbert16.Flags.Intrinsic.MirrorSample
public import Hilbert16.Flags.OutwardReal

@[expose] public section

/-! The joint family of moving and fixed-anchor tests
admits reflection, including the common side test. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Outward
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects)
attribute [local irreducible] sampleBorder
include hs he

theorem mixed_reflect (i : Fin (n+1)) : Tendsto TracePoint.reflect ((mixed S E).pool i) ((mixed S E).pool i) := by
  apply reflect_gather
  rintro e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · exact ⟨_,.inl ⟨P,hp,_,_,Deck.SampleSet.mapped_overlap hu,rfl⟩,(hs P hp).copies hu hr⟩
  exact ⟨_,.inr ⟨P,hp,ht,hx,rfl⟩,(he P hp).copies i ht hx⟩

theorem mixed_mirrored (hc : L.FreezeContext M y bg)
    (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0) :
    (mixedRegister S E).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (mixed_avoids hc hm hf)
  · rintro i _ (⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl ⟨P,hp,rfl⟩,(he P hp).sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,P.H.reflect_sight i⟩
  rintro q j ((⟨P,hp,i,hi,rfl⟩|⟨P,hp,hj⟩)|⟨i,hi,hj⟩)
  · exact ⟨_,.inl (.inl ⟨P,hp,i,hi,rfl⟩),(he P hp).joint i⟩
  · obtain ⟨g,hg,h⟩ := (hs P hp).inward hj
    exact ⟨g,.inl (.inr ⟨P,hp,hg⟩),h⟩
  exact ⟨_,.inr ⟨i,hi,hj.reflect (mixed_reflect hs he i) hc.symm⟩,le_rfl⟩

end Hilbert16.Flags.Layout.Outward
