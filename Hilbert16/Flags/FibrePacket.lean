module

public import Hilbert16.Flags.FibreTests
public import Hilbert16.Flags.Intrinsic.RaySet

@[expose] public section

/-! A family of fixed-anchor tests as a geometric packet.
Its individual trajectories also occur in the original family. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late (SProd.sprod l m) B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "t" => (Fin.val i+1)
local notation "F" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

open Moving RealProfile

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
local notation "W" => (D.phase bg ε)
local notation "Z" => D.route bg ε base
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
attribute [local irreducible] sampleBorder

local notation "O" => OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base
local notation "O₁" => OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base
local notation "𝒰" => SProd.sprod m (atTop : Filter ℝ)
variable {a : α}


def OnFibre.packet (f : O a) (ha : ∀ᶠ x in 𝒰,(T.fibre a).a x=a) : L.RaySet bg y where
  β := β × ℝ
  m := 𝒰
  neBot := inferInstance
  a := a
  A := A
  B := R₀
  U := U
  p := q
  M := M
  drift := some 0
  T := T.fibre a
  same := ha
  «X» j := focus a (Z j)
  input i := focus a (D.raw bg i)
  hc := H.context
  hA := H.ample
  hU := hU
  tests := f

variable {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
local notation "C₀" => Outward.single S E'
variable {J : Set (ι→ℂ)}
include H hU
attribute [local irreducible] MasterTrial Tracks Moving.Similar

omit [m.NeBot] in
theorem OnFibre.individuals (hf : O a) (hp : ∀ᶠ x in 𝒰,∃ f : O₁ (a,x.1),f.packet H hU base ∈ E')
    (he : ∃ K ⊆ J,(T.fibre a).Endpoints (fun j => focus a (Z j)) K) :
    (T.fibre a).TravelsIndividually (fun j => focus a (W j)) (fun j => focus a (Z j)) (C₀).panel J := by
  refine visit_each (T:=T.fibre a) («X»:=fun j => focus a (Z j)) («W»:=fun j => focus a (W j)) (Q:=C₀) H.context H.ample hU hf.restore
    (fun i => hp.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hp.mono fun _ ⟨f,_⟩ => f.trial i)
    (hp.mono fun _ ⟨f,_⟩ => f.similar) ?_ he
  exact hp.mono fun _ ⟨f,hf⟩ => f.single_registration H hU base hf

end Deck
end Hilbert16.Flags.Layout


