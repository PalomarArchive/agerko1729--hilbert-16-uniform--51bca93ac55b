module

public import Hilbert16.Flags.Intrinsic.RegisterTriple
public import Hilbert16.Flags.Intrinsic.MirrorRays

@[expose] public section

/-! Reflection and simultaneous avoidance of the terminal
seam for the three classes of transitions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Outward
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
  [l.NeBot] (hs : ∀ P ∈ S,P.Reflects) (he : ∀ P ∈ E,P.Reflects) (hr : ∀ P ∈ H,P.Reflects)
attribute [local irreducible] sampleBorder

include hs he hr in
theorem together_reflect (i : Fin (n+1)) : Tendsto TracePoint.reflect ((together S E H).pool i) ((together S E H).pool i) := by
  apply reflect_gather
  rintro _ ((⟨P,hp,s,hu,hv,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · exact ⟨_,.inl (.inl ⟨P,hp,_,_,Deck.SampleSet.mapped_overlap hv,rfl⟩),(hs P hp).copies hv hu⟩
  · exact ⟨_,.inl (.inr ⟨P,hp,ht,hx,rfl⟩),(he P hp).copies i ht hx⟩
  exact ⟨_,.inr ⟨P,hp,rfl⟩,(hr P hp).copies i⟩

variable (hc : L.FreezeContext M y bg)
  (hm : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
  (hf : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0)
  (hg : ∀ P ∈ H,∀ᶠ x in P.T.flank 0 0,(P.X 0 x).1 0=(P.X 1 x).1 0)
include hc hm hf hg

theorem triple_avoids (j : Junction n (ι→ℂ)) (hj : j ∈ (triple S E H).edge 0) :
    ∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0 := by
  rcases hj.1 with ((h|⟨P,hp,i,hi,t,ht,ha,rfl⟩)|⟨i,hi,h⟩)
  · exact mixed_avoids hc hm hf j (.inl h)
  · have hu : i=0 := Fin.ext hi
    subst i
    change ∀ᶠ x in t,((P.X 0 x).1 0).im ≠ 0
    filter_upwards [(hg P hp).filter_mono ht,
      (show Tendsto _ _ _ from ha.le).eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  have hu : i=0 := Fin.ext hi
  subst i
  have ha : ∀ᶠ x in (together S E H).pool 0,x.after.1 0 = x.before.1 0 := by
    refine (gathered (allSamples S E H)).mpr ?_
    rintro _ ((⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).1 0=(P.D.raw bg 0 x).1 0
      rw [Deck.previous,ite_eq_left rfl]
      exact (hm P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    · exact hf P hp
    exact hg P hp
  obtain ⟨e,ht⟩ := h.2
  filter_upwards [(ht.mono_right inf_le_left).eventually ha,h.arrives.eventually (hc.off_axis 0 true)] with x he hx
  change (j.after x).1 0 = _ at he
  rwa [he]

include hs he hr
theorem triple_mirrored : (triple S E H).Mirrored := by
  refine Register.Mirrored.of_raw hc.symm ?_ ?_ (triple_avoids hc hm hf hg)
  · rintro i _ ((⟨P,hp,rfl⟩|⟨P,hp,rfl⟩)|⟨P,hp,rfl⟩)
    · exact ⟨_,.inl (.inl ⟨P,hp,rfl⟩),(he P hp).sight i⟩
    · exact ⟨_,.inl (.inr ⟨P,hp,rfl⟩),P.H.reflect_sight i⟩
    exact ⟨_,.inr ⟨P,hp,rfl⟩,(hr P hp).sight i⟩
  rintro q j ⟨((hj|⟨P,hp,i,hi,t,ht,ha,rfl⟩)|⟨i,hi,hj⟩),k,hk,σ,hb⟩
  · obtain ⟨p,hp,he⟩ := (single_mirrored hs he hc hm hf).edges q j ⟨.inl hj,k,hk,σ,hb⟩
    exact ⟨p,(triple_left S E H).2 q hp,he⟩
  · have hs' := (P.T.reflect_flank i 0).mono_left ht
    let w := P.front i (map reflectArg t) hs'
    have hu := ((hr P hp).upper i).smaller (fun _ hd => ht.trans (P.T.flank_active i 0 hd))
    have hl := ((hr P hp).lower i).smaller (fun _ hd => ht.trans (P.T.flank_child_active i 0 hd))
    have he : L.SingleBorder y bg i false (map (P.X (i.val+1)) (map reflectArg t)) := by
      rw [map_map,map_congr hu,← map_map]
      exact ha.reflect hc.symm
    have hm : (P.front i t ht).MapsReflection w reflectArg :=
      ⟨tendsto_map,hu,hl,hu.fun_comp (coord i)⟩
    exact ⟨w,⟨.inl (.inr ⟨P,hp,i,hi,_,_,he,rfl⟩),i,hi,false,he⟩,hm.refines⟩
  have hu := hb.reflect hc.symm
  rw [map_map] at hu
  exact ⟨_,⟨.inr ⟨i,hi,hj.reflect (together_reflect hs he hr i) hc.symm⟩,k,hk,σ,hu⟩,le_rfl⟩

end Hilbert16.Flags.Layout.Outward
