module

public import Hilbert16.Flags.OutwardMixed
public import Hilbert16.Flags.Intrinsic.BorderHeight

@[expose] public section

/-! At the terminal transition the free first scale carries
the sign of the flank on both samples. -/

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


namespace Outward
variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc

theorem mixed_avoids
    (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0)
    (j : Junction n Y) (hj : j ∈ (mixedRegister S E).edge 0) : ∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0 := by
  have ha : ∀ᶠ x in (mixed S E).pool 0,x.after.1 0 = x.before.1 0 := by
    refine (gathered (samples S E)).mpr ?_
    rintro _ (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).1 0=(P.D.raw bg 0 x).1 0
      rw [Deck.previous,ite_eq_left rfl]
      exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    exact he P hp
  rcases hj with ((⟨P,hp,i,hi,rfl⟩ | ⟨P,hp,i,hi,s,hr,hu,rfl⟩) | ⟨i,hi,hp⟩)
  all_goals
    have ht : i=0 := Fin.ext hi
    subst i
  · have hj := (P.hv 0).narrow P.hc P.hU
    change ∀ᶠ x in P.T.moving.narrow 0 0,((P.inputs 0 x).1 0).im ≠ 0
    filter_upwards [(he P hp).filter_mono (P.T.moving.narrow_flank _ _),hj.eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  · change ∀ᶠ x in s,((P.D.previous bg P.base 0 x).1 0).im ≠ 0
    rw [Deck.previous,ite_eq_left rfl]
    filter_upwards [(hs P hp).filter_mono hu.late,hu.2.eventually (hc.off_axis 0 false)] with x he hx
    rwa [he]
  obtain ⟨e,ht⟩ := hp.2
  filter_upwards [(ht.mono_right inf_le_left).eventually ha,hp.arrives.eventually (hc.off_axis 0 true)] with x he hx
  change (j.after x).1 0 = _ at he
  rwa [he]

end Outward
end Hilbert16.Flags.Layout

