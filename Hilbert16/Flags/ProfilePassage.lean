module

public import Hilbert16.Flags.ProfilePass

@[expose] public section

/-! One common ordinary domain for the derivative trees
of an implicit pivot. Only the denominator needs a
new ordinary nonvanishing test. -/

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

abbrev Passage (t : PanelGate l) (J : Set Y) (v : ι→ℝ) (D : Tree n Y (n+1)) :=
  P.Passage (h.gate t) J (lift v) D

theorem gate_limits (t : PanelGate l) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (he : (h.gate t).panel.Fits J D) (hc : D.Clean) :
    ∀ᶠ u in atTop,(h.gate u).Limits D (D.centerValue (lift y)) := by
  have ha : AnalyticAt ℂ D.centerValue (lift y) := by
    rw [Tree.center_array];exact he.legal.analytic_array _ _ (h.mem_target hj)
  have hf : ((V).register t).panel.Fits J D := ⟨he.legal,(h.prior t).checked he.checked⟩
  filter_upwards [h.limits (clean_cleared hc he.legal) hj ha.continuousAt hf,(h.tightens t hj).1] with u hu ht
  have hf' : ((V).register u).panel.Fits J D := ⟨he.legal,(h.prior u).checked (ht.checked he.checked)⟩
  exact hu.observed h.context hf'

theorem passage_of_derivatives (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hp : P.Archived (h.gate t) J) (hf : (h.gate t).panel.Fits J D) (hc : D.Clean)
    (hn : (T).partialTip D (lift y)≠0)
    (hd : ∀ w,Nonempty ((P.motion L bg w).Derivative L bg D (h.gate t) J)) :
    ∃ K⊆J,b ⁻¹' K ∈ 𝓝 (lift y) ∧ ∀ᶠ a' in atTop,h.Passage a' K v D := by
  let H := (hd (lift v)).some
  let K := J ∩ {w | (T).partialTip D w ≠ 0}
  have hk : K⊆J := inter_subset_left
  have ht : Tendsto b (𝓝 (lift y)) (𝓝 (lift y)) := by
    simpa only [h.ready.value] using (h.ready.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  have hz := (H.slopes.tip _ (h.mem_target hj)).continuousAt.eventually_ne hn
  have hu := h.tightens t hj
  have he := h.gate_limits t hj H.fits H.clean
  have hs : (P₁).Record (h.gate t) J := ⟨hp.2.1.1,hp.2.1.2,Profile.Entry.latest hf hc H hn⟩
  refine ⟨K,hk,inter_mem hj (ht.eventually hz),?_⟩
  filter_upwards [hu.1,he,hs.safety hu,hp.2.controls hu] with u hr hU hs hh
  exact Profile.passage_of_limits hr hk hp hf hc hn hd H hU (fun _ hx => hx.2) hs hh

theorem Passage.transport {g' : α→E→Y} {N' : ℝ} (hg : Readiness L bg y P₁ g' N')
    (hp : h.Passage t J v D) (hk : K⊆J) (hj : (P₁).ordinary L bg ⁻¹' K ∈ 𝓝 (lift y))
    (ht : ∀ q ≤ n+1,(h.gate t).panel.Transports (hg.gate a').panel J K q) : hg.Saved :=
  ⟨K,hj,_,hp.next.transport hk ht⟩

end Readiness
end Hilbert16.Flags.RealProfile

