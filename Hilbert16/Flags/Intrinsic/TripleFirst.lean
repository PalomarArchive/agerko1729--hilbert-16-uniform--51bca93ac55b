module

public import Hilbert16.Flags.Intrinsic.GateTriple

@[expose] public section

/-! In a chart without solved slots all transitions use
a single physical input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ} [l.NeBot]
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
attribute [local irreducible] sampleBorder

def RaySet.Same (P : L.RaySet bg y) := ∀ i : Fin (n+1),P.X i.val =ᶠ[P.T.flank i 0] P.X (i.val+1)

theorem RaySet.first (h : ∀ P ∈ H,M ≤ P.A ∧ P.Same) :
    (RaySet.inner H).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ ⟨P,hp,rfl⟩ F ⟨v,hv⟩
    exact ((P.tests.trial i).freezes P.hc P.hA P.hU (hv P.A (h P hp).1)).mono fun _ he => ⟨v,he⟩
  rintro q _ ⟨P,hp,i,hi,s,hs,he,rfl⟩
  exact ⟨i,hi,((h P hp).2 i).filter_mono hs,.rfl,false,he.le⟩

namespace Outward
theorem triple_first (hs : ∀ P ∈ S,M ≤ P.A ∧ ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
      P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i)
    (he : ∀ P ∈ E,M ≤ P.A ∧ P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1))
    (hr : ∀ P ∈ H,M ≤ P.A ∧ P.Same) : (triple S E H).Fewer (Register.first L M bg y) := by
  have h := mixed_first hs he
  have hh : (Deck.SampleSet.register S (TestPath.FixedSet.register E)).Fewer (Register.first L M bg y) :=
    ⟨h.1,fun i _ hx => h.2 i (.inl hx)⟩
  refine (testing_fewer ..).trans (diagonal (E:=allSamples S E H) (hh.both (RaySet.first hr)) ?_)
  rintro i e ((⟨P,hp,s,_,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · exact (hs P hp).2 i s hu
  · exact (he P hp).2.2 i
  exact (hr P hp).2 i
end Outward

namespace GateTriple
variable (R : L.GateTriple bg y)
structure Diagonal : Prop where
  pair : R.toGateRegister.Diagonal
  rays : ∀ d k P,P ∈ R.rays d k → ∀ v,(P.delay v).Same

theorem Diagonal.first {R : L.GateTriple bg y} (h : R.Diagonal) (M : ℝ) :
    ∀ᶠ g in atTop,(R.register g).Fewer (Register.first L M bg y) := by
  filter_upwards [eventually_ge_atTop (PanelGate.basic l M)] with g hg
  refine Outward.triple_first ?_ ?_ ?_
  · rintro P ⟨k,hp,he⟩
    exact ⟨(he.weaken hg).1,h.pair.samples k P hp⟩
  · rintro P ⟨d,k,hp,he,_⟩
    exact ⟨(he.weaken hg).1,h.pair.individuals d k P hp⟩
  rintro _ ⟨P,d,k,v,hp,he,_,_,rfl⟩
  exact ⟨(he.weaken hg).1,h.rays d k P hp v⟩
end GateTriple
end Hilbert16.Flags.Layout
