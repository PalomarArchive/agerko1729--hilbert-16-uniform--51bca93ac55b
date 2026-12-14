module

public import Hilbert16.Flags.IndividualProfile
public import Hilbert16.Flags.OutwardTest
public import Hilbert16.Flags.Intrinsic.VisitsCompact

@[expose] public section

/-! Each moving sample and its late fixed-path samples
supply the visits required for uncharged recovery
on the common mixed register. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
local notation "P₀" => (D.raw bg i)
local notation "W₀" => (coord i ∘ P₀)
local notation "W" => (D.phase bg ε)

local notation "Z" => D.route bg ε base
local notation "P₁" => D.previous bg base i
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving Outward
attribute [local irreducible] sampleBorder

variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "Q₀" => mixedRegister S E
local notation "O" => OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base


def OnPath.packet {a : β} (f : O a) : TestPath.FixedSet L bg y where
  a := T.a a
  «b» := T.b a
  A := A
  B := R₀
  U := U
  p := q
  M := M
  drift := some 0
  T := T.D a
  «X» j z := Z j (a,z)
  «W» j z := W j (a,z)
  hc := H.context
  hA := H.ample
  hU := hU
  hv := f.trial
  hw := f.similar

include H hU
omit [m.NeBot] [l.NeBot] in
lemma OnPath.own {a : β} (f : O a) : (f.packet H hU base).OwnPhase := fun _ => .rfl

omit [m.NeBot] in
lemma OnPath.registration {a : β} (f : O a) (he : f.packet H hU base ∈ E) :
    T.FixedAcceptance H.context H.ample hU W Z Q₀ a := by
  intro hv hw
  obtain ⟨hs,hj⟩ := (f.packet H hU base).accepted he
  exact ⟨fun i => .inl (hs i),fun i => .inl (.inl (hj i))⟩

variable (hs : H.packet base ∈ S) (hf : ∀ᶠ a in m, ∃ f : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a, f.packet H hU base ∈ E)
include h hR H hu G hU K hs hf

theorem Bounds.mixed_visits (hj : ∃ F ⊆ J,T.Endpoints Z F) :
    T.Visits W Z (Q₀).panel J ∧ T.TravelsIndividually W Z (Q₀).panel J ∧ T.OutwardTest (mixed S E) W Z := by
  have ht : H.Accepted base Q₀ := by
    obtain ⟨hv,hp⟩ := (H.packet base).accepted (TestPath.FixedSet.register E) hs
    exact ⟨hv,fun i s ht hu => .inl (hp i s ht hu)⟩
  refine ⟨G.visits_compact h hR H hu hU K base Q₀ hj ht,?_,G.outward h hR H hu K base hs⟩
  have ha : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU W Z Q₀ a :=
    hf.mono fun _ ⟨f,hf⟩ => f.registration H hU base hf
  exact visit_each («X»:=Z) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hf.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hf.mono fun _ ⟨f,_⟩ => f.trial i)
    (hf.mono fun _ ⟨f,_⟩ => f.similar) ha hj

theorem Bounds.traverse (hj : ∃ F ⊆ J,T.Endpoints Z F) (hz : ∀ᶠ x in T.points 0 (T.zone 0),(base x).1 0 = T.Z 0 x)
    {F : Tree n (ι→ℂ) (n+1)} (hF : (Q₀).panel.Fits J F) : T.Traversal W Z J F := by
  obtain ⟨hv,hi,_⟩ := G.mixed_visits h hR H hu hU K base hs hf hj
  exact hv.traversal hi (G.phases h hR H hu K).1 hz hF

end Deck
end Hilbert16.Flags.Layout


