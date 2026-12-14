module

public import Hilbert16.Flags.OutwardSamples
public import Hilbert16.Flags.OutwardLimit
public import Hilbert16.Flags.Intrinsic.FixedLimits
public import Hilbert16.Flags.Intrinsic.SampleFirst

@[expose] public section

/-! The common register preserves centre convergence and
all-order negative-term exclusion, including on outer tests. -/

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
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
local notation "Q" => mixedRegister S E

theorem mixed_ends (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J) : (Q).EndsIn J := by
  refine ends (E:=samples S E) (Deck.SampleSet.ends (TestPath.FixedSet.ends he) hs) ?_
  rintro e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).2 ∈ J
    rw [Deck.previous,ite_eq_left rfl]
    exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
  exact (he P hp).filter_mono (P.T.moving.flank_le 0 0)

theorem mixed_limits (hc : D.Cleared J 0) (he : ∀ P ∈ E,P.Complete D J c)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c D le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => D.centerValue (P.base x).2) (Deck.late P.m P.B) (𝓝 c)) :
    (Q).Limits D c := by
  refine limits (E:=samples S E) (Deck.SampleSet.limits (TestPath.FixedSet.limits hc he) hc hv hb hz) ?_
  rintro i e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · have hh : s ≤ Deck.late P.m P.B := ((hu 1 one_pos).trans inf_le_left).trans inf_le_left
    exact (hv P hp).adjacent hc ((hb P hp).filter_mono hh) ((hz P hp).mono_left hh) hr hu
  exact (he P hp).flank hc i

theorem mixed_first (hs : ∀ P ∈ S,M ≤ P.A ∧ ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
      P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i)
    (he : ∀ P ∈ E,M ≤ P.A ∧ P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1)) :
    (Q).Fewer (Register.first L M bg y) := by
  have hS : ∀ P ∈ S,M ≤ P.A ∧ P.Same := fun P hp => ⟨(hs P hp).1,fun i s h => (hs P hp).2 i s h.1⟩
  have hE : ∀ P ∈ E,M ≤ P.A ∧ P.Same := by
    intro P hp
    obtain ⟨ha,hp,ht⟩ := he P hp
    exact ⟨ha,fun i => ⟨(ht i).filter_mono (P.T.moving.narrow_flank _ _),(hp i).filter_mono (P.T.moving.narrow_flank _ _)⟩⟩
  refine diagonal (E:=samples S E) (Deck.SampleSet.first (TestPath.FixedSet.first hE) hS) ?_
  rintro i e (⟨P,hp,s,hr,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)
  · exact (hs P hp).2 i s hu
  exact (he P hp).2.2 i

end Outward
end Hilbert16.Flags.Layout

