module

public import Hilbert16.Flags.DeckAttest
public import Hilbert16.Flags.RegisterVisit

@[expose] public section

/-! Sight of a raw restored profile and its restriction to
the corresponding moving geometric input. -/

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
variable {F : Point n (ι→ℂ) → ℂ}
open Response

def Data.sight (i : Fin (n+1)) : L.Sight bg y i :=
  ⟨β × ℂ,D.raw bg i,Prod.snd,D.active bg B i A p,H.site⟩

omit [m.NeBot] in
lemma Data.first : H.sight i ∈ (Register.first L M bg y).active i := by
  rintro F ⟨S,hs⟩
  exact (H.freezes (hs A H.ample)).mono fun _ hv => ⟨S,hv⟩

include h hR H hu G hU
theorem Bounds.tests (hF : (H.sight i).Tests F) :
    ((G.trial (i:=i) h hR H hu).sight H.context H.ample hU).Tests F := by
  obtain ⟨η,hη,S,hs⟩ := ((TestPath.small_parameters one_pos).and hF).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1),G.read h hR H (i:=i)] with δ hd hr
  have hδ := hd.2.trans_lt (half_lt_self hη.1)
  have he := G.active h hR H (i:=i) ⟨hd.1,hδ.le.trans hη.2⟩ hδ
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hp,Z,hh⟩ := hs N
  refine ⟨r,hp,Z,?_⟩
  filter_upwards [hh.filter_mono he,hr] with x hx hr
  change L.FrozenAt bg i F S N r (jetPrice i (g x) x.2 Z) (g x)
  rw [hr]
  exact hx

include K
lemma Bounds.near (hF : (H.sight i).Tests F) : T.NearRow i (F ∘ g) :=
  (G.trial h hR H hu).near H.context H.ample hU (G.restores h hR H K) (G.tracks h hR H hu) (G.tests h hR H hu hU hF)

end Deck
end Hilbert16.Flags.Layout

