module

public import Hilbert16.Flags.ProfileArchive
public import Hilbert16.Flags.Intrinsic.ProfileLimits
public import Hilbert16.Flags.Variations.ObservedLimit
public import Hilbert16.Flags.RegularSignal

@[expose] public section

/-! An observed register contains the two sides of each
junction. Shrinking a gate preserves measurements and
allows unit slopes to be read there as well. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric


variable {M : ℝ} {t : PanelGate l} {J : Set (ι→ℂ)} {Z₀ : L.Register bg y} [l.NeBot]
local notation "b" => P.ordinary L bg
local notation "V" => rawTriple L bg y P g b
local notation "C" => GateTriple.register V t
local notation "S" => GateRegister.register (GateTriple.toGateRegister V) t
local notation "Λ" => moving l B
local notation "T" => Profile.motion L bg P (lift v)
local notation "hD" => Panels.Differentiates (Register.panel Z₀) J (GraphTangent.sense L bg T) (GraphTangent.atTip T) (n+1)
variable (h : Readiness L bg y P g M)
include h
variable {K : Set (ι→ℂ)} {a' : PanelGate l}

namespace Readiness

def gate (t : PanelGate l) := ((V).register t).observed h.context

theorem fewer (ht : t ≤ a') : (h.gate a').Fewer (h.gate t) :=
  ((V).fewer ht).observed h.context

theorem prior (t : PanelGate l) : ((V).register t).Fewer (h.gate t) :=
  ((V).register t).extra_observed h.context

omit [l.NeBot] in
lemma mem_target (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : lift y ∈ J := by
  have he := mem_of_mem_nhds hj
  change b (lift y) ∈ J at he
  rwa [h.ready.value] at he

theorem tightens (t : PanelGate l) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) :
    Profile.Tightens (h.gate t) J atTop h.gate := by
  have ht : ∀ᶠ u in atTop,(h.gate u).Refines (h.gate t) :=
    (eventually_ge_atTop t).mono fun _ hu => (h.fewer hu).refines
  refine ⟨ht,fun E' he hc S' hs => ?_⟩
  have ha : AnalyticAt ℂ E'.centerValue (lift y) := by
    rw [Tree.center_array];exact he.legal.analytic_array _ _ (h.mem_target hj)
  have hf : ((V).register t).panel.Fits J E' := ⟨he.legal,(h.prior t).checked he.checked⟩
  filter_upwards [h.limits (clean_cleared hc he.legal) hj ha.continuousAt hf,ht] with u hu ht
  have hf' : ((V).register u).panel.Fits J E' := ⟨he.legal,(h.prior u).checked (ht.checked he.checked)⟩
  exact (hu.observed h.context hf').inside le_rfl hs

def Saved := ∃ J,b ⁻¹' J ∈ 𝓝 (lift y) ∧ ∃ t,P.Archived (h.gate t) J

def Available (D : Tree n Y (n+1)) := ∃ J,b ⁻¹' J ∈ 𝓝 (lift y) ∧ ∃ t,(h.gate t).panel.Fits J D

theorem saved_controls (hs : h.Saved) : ∀ᶠ t in atTop,P.Safety (h.gate t) ∧ ∀ v,P.Limited (h.gate t) v := by
  obtain ⟨J,hj,t,ht⟩ := hs
  exact ht.2.controls (h.tightens t hj)

theorem saved_common (hs : h.Saved) (hf : h.Available D) :
    ∃ J,b ⁻¹' J ∈ 𝓝 (lift y) ∧ ∀ᶠ t in atTop,P.Archived (h.gate t) J ∧ (h.gate t).panel.Fits J D := by
  obtain ⟨J,hj,t,ht⟩ := hs
  obtain ⟨K,hk,u,hu⟩ := hf
  refine ⟨J∩K,inter_mem hj hk,?_⟩
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop u] with a ha hb
  exact ⟨ht.restrict (h.fewer ha).refines inter_subset_left,
    hu.legal.restrict inter_subset_right,(h.fewer hb).checked hu.checked⟩

end Readiness
end Hilbert16.Flags.RealProfile
