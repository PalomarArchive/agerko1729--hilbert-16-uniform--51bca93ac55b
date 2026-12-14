module

public import Hilbert16.Flags.DeckVisits
public import Hilbert16.Flags.IndividualInput
public import Hilbert16.Flags.IndividualTrack
public import Hilbert16.Flags.IndividualSurvey
public import Hilbert16.Flags.IndividualReading

@[expose] public section

/-! The same tests run forward on a single anchor with the
unchanged interpolation and exact active rows. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}

local notation "ℛ" => T.points 0 (T.zone i)

variable {y : ι→ℝ}

structure ProfileTest (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ)
    (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n (ι→ℂ))
    (R : Fin (n+1) → β × ℂ → Point n (ι→ℂ)) : Prop where
  trial : ∀ i,T.MasterTrial y bg i (X (i.val+1))
  track : ∀ i,T.Tracks i (X (i.val+1))
  restore : ∀ i,T.Restores bg i (X (i.val+1))
  read : ∀ i,T.AgreesAt i (X (i.val+1)) (R i)
  weight : T.Weights W
  side : T.SidePhase W
  similar : T.Similar W

end Hilbert16.Flags.Layout.Moving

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
open Moving
attribute [local irreducible] sampleBorder


def OnPath (a : β) := (T.D a).moving.ProfileTest bg y (fun j => restrictAt a (W j))
    (fun j => restrictAt a (Z j)) (fun j => restrictAt a (D.raw bg j))

include h hR H hu G K
theorem Bounds.profile : T.ProfileTest bg y W Z (D.raw bg) := by
  obtain ⟨hw,hp,hs⟩ := G.phases h hR H hu K
  exact ⟨fun _ => G.trial h hR H hu,fun _ => G.tracks h hR H hu,fun _ => G.restores h hR H K,
    fun _ => G.reading h hR H,hw,hp,hs⟩

include he hr
theorem Bounds.profiles : ∀ᶠ a in m,OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a := by
  have hb := G.profile h hR H hu K base
  filter_upwards [eventually_all.mpr (fun i => G.individual_trial (i:=i) h hR H hu he hr),
    eventually_all.mpr (fun i => (G.rapid (i:=i) h hR H hu).each),eventually_all.mpr (fun i => (hb.restore i).each),
    eventually_all.mpr (fun i => (hb.read i).each)] with a hv ht hs h₀
  refine ⟨hv,ht,hs,h₀,?_,Moving.Tracks.sidePhase ht,comparable ht⟩
  exact Moving.Restores.weights hs ht hv H.context (H.fixed.pos.trans_le H.ample)

include hU
theorem Bounds.individual_visits (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) Ω (𝓝 (lift y)))
    (hQ : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU W Z Q a) : T.TravelsIndividually W Z Q.panel J := by
  have hp := G.profiles h hR H hu K base he hr
  exact visit_each («X»:=Z) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hp.mono fun _ ha => ha.track i) (fun i => hp.mono fun _ ha => ha.trial i)
    (hp.mono fun _ ha => ha.similar) hQ (h.endpoints hR base hj hb)

end Deck
end Hilbert16.Flags.Layout


