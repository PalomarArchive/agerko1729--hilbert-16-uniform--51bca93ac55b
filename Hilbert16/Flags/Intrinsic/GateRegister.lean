module

public import Hilbert16.Flags.Intrinsic.PanelGate
public import Hilbert16.Flags.Intrinsic.MirrorSingles
public import Hilbert16.Flags.OutwardMixed

@[expose] public section

/-! A directed family of registrations for prescribed classes
of moving tests and individual rays. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
local notation "Y" => (ι → ℂ)
local notation "X" => Point n Y
attribute [local irreducible] sampleBorder

lemma Register.Fewer.trans {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P Q R : L.Register bg y} (h : P.Fewer Q) (g : Q.Fewer R) :
    P.Fewer R := ⟨fun i => (h.1 i).trans (g.1 i),fun i => (h.2 i).trans (g.2 i)⟩

structure GateRegister where
  moving : ℕ → Set (Deck.SampleSet L bg y)
  fixed : ℕ → ℕ → Set (TestPath.FixedSet L bg y)

namespace GateRegister
variable {L bg y} (R : L.GateRegister bg y) (g b : PanelGate l)

def samples : Set (Deck.SampleSet L bg y) :=
  {P | ∃ k,P ∈ R.moving k ∧ g.Enables P.A P.B P.p P.d k}

def individuals : Set (TestPath.FixedSet L bg y) :=
  {P | ∃ d k,P ∈ R.fixed d k ∧ g.Enables P.A P.B P.U d k ∧ P.a ∈ g.anchors P.A P.B P.U}

def register [l.NeBot] := Outward.single (R.samples g) (R.individuals g)

variable {g b}

lemma samples_anti : Antitone R.samples := by
  rintro g b h P ⟨k,hP,hk⟩
  exact ⟨k,hP,hk.weaken h⟩
lemma individuals_anti : Antitone R.individuals := by
  rintro g b h P ⟨d,k,hP,hk,ha⟩
  exact ⟨d,k,hP,hk.weaken h,h.2.2.2 _ _ _ ha⟩

variable [l.NeBot]

lemma fewer (h : g ≤ b) : (R.register b).Fewer (R.register g) :=
  Outward.single_mono (R.samples_anti h) (R.individuals_anti h)

lemma checked {q : ℕ} {U : Tree n Y q} (h : (R.register g).panel.Checked U) :
    ∀ᶠ b in atTop,(R.register b).panel.Checked U :=
  (eventually_ge_atTop g).mono fun _ hb => (R.fewer hb).checked h

structure Symmetric : Prop where
  samples : ∀ k P,P ∈ R.moving k → P.Reflects ∧ ∀ᶠ x in Deck.late P.m P.B,(P.base x).1 0=(P.D.raw bg 0 x).1 0
  individuals : ∀ d k P,P ∈ R.fixed d k → P.Reflects ∧ ∀ᶠ x in P.T.moving.flank 0 0,(P.inputs 0 x).1 0=(P.inputs 1 x).1 0

structure Diagonal : Prop where
  samples : ∀ k P,P ∈ R.moving k → ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
    P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i
  individuals : ∀ d k P,P ∈ R.fixed d k → P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1)

variable {R} {M : ℝ}

theorem Symmetric.mirrored (h : R.Symmetric) (hc : L.FreezeContext M y bg) (g : PanelGate l) :
    (R.register g).Mirrored :=
  Outward.single_mirrored (fun _ ⟨_,hp,_⟩ => (h.samples _ _ hp).1)
    (fun _ ⟨_,_,hp,_⟩ => (h.individuals _ _ _ hp).1) hc
    (fun _ ⟨_,hp,_⟩ => (h.samples _ _ hp).2) (fun _ ⟨_,_,hp,_⟩ => (h.individuals _ _ _ hp).2)

theorem Diagonal.first (h : R.Diagonal) (M : ℝ) :
    ∀ᶠ g in atTop,(R.register g).Fewer (Register.first L M bg y) := by
  filter_upwards [eventually_ge_atTop (PanelGate.basic l M)] with g hg
  refine (Outward.single_fewer (R.samples g) (R.individuals g)).trans (Outward.mixed_first (M:=M) ?_ ?_)
  · rintro P ⟨k,hp,he⟩
    exact ⟨(he.weaken hg).1,h.samples k P hp⟩
  rintro P ⟨d,k,hp,he,_⟩
  exact ⟨(he.weaken hg).1,h.individuals d k P hp⟩

end GateRegister
end Hilbert16.Flags.Layout
