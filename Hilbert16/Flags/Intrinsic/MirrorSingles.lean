module

public import Hilbert16.Flags.Intrinsic.MirrorMixed
public import Hilbert16.Flags.Variations.SingleBorder

@[expose] public section

/-! Reflection of individual border probes and their
outward register. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}

  {side : Bool} {i : Fin (n+1)} {e : Filter (Point n (ι→ℂ))}


theorem SingleBorder.reflect (h : L.SingleBorder y bg i side e)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    L.SingleBorder y bg i side (map star e) := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  refine ((h.reflect ht hs).single ht.reflect hp i side).mono ((map_mono hv).trans ?_)
  rw [map_map,← map_congr ((h.reflect_point hs ht).filter_mono (P.border_le p i side))]
  exact map_mono (h.reflect_border hs ht i side)

namespace Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects)
attribute [local irreducible] sampleBorder
include hs he

theorem single_mirrored (hc : L.FreezeContext M y bg)
    (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0) :
    (single S E).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (fun j hj => mixed_avoids hc hm hf j ((single_fewer S E).2 0 hj))
  · rintro i _ (⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl ⟨P,hp,rfl⟩,(he P hp).sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,P.H.reflect_sight i⟩
  rintro q j ⟨((⟨P,hp,i,hi,rfl⟩|⟨P,hp,hj⟩)|⟨i,hi,hj⟩),k,hk,σ,hb⟩
  · exact ⟨_,⟨.inl (.inl ⟨P,hp,i,hi,rfl⟩),k,hk,σ,hb⟩,(he P hp).joint i⟩
  · obtain ⟨i,hi,s,hr,h,rfl⟩ := hj
    let e := P.D.junction bg P.base i (map reflectArg s) (Deck.SampleSet.mapped_rises h.1 hr)
    have hu := ((sampleBorder_reflect hc.symm i false).comp h.2).congr' (Deck.SampleSet.mapped_raw h.1).symm
    have hj : e ∈ P.joints q := ⟨i,hi,_,_,⟨Deck.SampleSet.mapped_overlap h.1,tendsto_map'_iff.mpr hu⟩,rfl⟩
    have hf : L.SingleBorder y bg k σ (map (P.D.raw bg i) (map reflectArg s)) := by
      rw [map_map,map_congr (Deck.SampleSet.mapped_raw h.1),← map_map]
      exact hb.reflect hc.symm
    exact ⟨e,⟨.inl (.inr ⟨P,hp,hj⟩),k,hk,σ,hf⟩,((hs P hp).mapped_junction h.1 hr).refines⟩
  have hu := hb.reflect hc.symm
  rw [map_map] at hu
  exact ⟨_,⟨.inr ⟨i,hi,hj.reflect (mixed_reflect hs he i) hc.symm⟩,k,hk,σ,hu⟩,le_rfl⟩

end Outward
end Hilbert16.Flags.Layout
