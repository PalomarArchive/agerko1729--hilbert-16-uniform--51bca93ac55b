module

public import Hilbert16.Flags.DeckCost
public import Hilbert16.Flags.DeckRoaming
public import Hilbert16.Flags.DeckReading
public import Hilbert16.Flags.Segment.Weights
public import Hilbert16.Flags.Segment.TrackPhase
public import Hilbert16.Flags.TreeTravel

@[expose] public section

/-! Inputs on the moving geometry have the required regularity,
costs, and comparisons to the master phases. -/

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

variable (K : D.Charges bg A B p ε)
include h hR H G K

theorem Bounds.restores : T.Restores bg i g := by
  have hx := G.jets t ℛ (h.late hR) (G.protected h hR)
  refine ⟨?_,?_,?_,fun j => G.costs h hR H K j,G.cover h hR H _⟩
  · filter_upwards [(T.anchor _ _).eventually h] with x hx
    rw [hx.1]
    exact .of_forall fun _ => rfl
  · intro j
    exact hx.smooth.mono fun _ hh => (contDiffAt_pi.mp hh j).of_le (by norm_num)
  intro j
  have hv := hx.comp (ContinuousLinearMap.proj j : (ι→ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  refine ⟨1,?_⟩
  filter_upwards [(hv.jets 1 one_pos one_le_two).eventually_le_const one_pos] with x hh
  rw [norm_iteratedFDeriv_one] at hh
  exact hh

omit h hR H G K [l.NeBot] [Fintype ι] in
theorem comparable {F : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (ht : ∀ i,T.Tracks i (F i)) : T.Similar (fun i => coord i ∘ F i) := by
  intro i
  refine Expansion.Collars.comparable_of_bounded ?_
  filter_upwards [TestPath.small_parameters one_pos] with δ hδ
  have hv := ((ht i i le_rfl).mono_left (T.collar_zone i 0 hδ)).norm
  rw [norm_zero] at hv
  refine ⟨1,?_⟩
  filter_upwards [hv.eventually_le_const one_pos] with x hx
  exact (norm_sub_rev _ _).trans_le hx

omit h hR G K [l.NeBot] [m.NeBot] in
lemma Data.context : L.FreezeContext M y bg := ⟨H.fixed,H.analytic,H.symmetry⟩

omit h hR G K H [l.NeBot] [m.NeBot] [Fintype ι] in
def phase (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (i : Fin (n+1)) :=
  coord i ∘ D.actual bg ε (i.val+1)

include hu
theorem Bounds.phases : T.Weights (D.phase bg ε) ∧ T.SidePhase (D.phase bg ε) ∧ T.Similar (D.phase bg ε) := by
  have ht i := G.tracks h hR H hu (i:=i)
  have hf i := G.trial h hR H hu (i:=i)
  have hs i := G.restores h hR H K (i:=i)
  exact ⟨Moving.Restores.weights hs ht hf H.context (H.fixed.pos.trans_le H.ample),Moving.Tracks.sidePhase ht,comparable ht⟩

omit h hR G K in
theorem Data.transport (hR : R₀+2 ≤ B) (hq : 2 ≤ q) (hU : q < U) (a : β→ℝ) (ha : ∀ x,-R₀ < a x) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ T : L.Roaming m A R₀ U q 0,T.M = M ∧ T.d = a ∧ D.At bg ε T ∧
      D.Bounds bg y A B p U ε d ∧ D.Charges bg A B p ε ∧
      T.Weights (D.phase bg ε) ∧ T.SidePhase (D.phase bg ε) ∧ T.Similar (D.phase bg ε) := by
  filter_upwards [H.roaming hR hq hU hu a ha,H.ranges (hq.trans hU.le) hu,H.charges] with ε ht hg hk
  obtain ⟨T,hm,hd,ha⟩ := ht
  exact ⟨T,hm,hd,ha,hg,hk,hg.phases ha (by linarith) H hu hk⟩

end Deck
end Hilbert16.Flags.Layout

