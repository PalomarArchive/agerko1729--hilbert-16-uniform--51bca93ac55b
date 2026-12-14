module

public import Hilbert16.Flags.AxisReading

@[expose] public section

/-! Real directional derivatives in the complete signed
algebra have the same analytic reading on the sides. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (A : ℝ)

def wideFilter := (L.originFilter y bg ⊓ L.interiorFilter bg (lift y)) ⊔ L.zoneFilter y bg A

lemma wide_ordinary : Tendsto Prod.snd (L.wideFilter y bg A) (𝓝 (lift y)) :=
  ((L.interiorFilter_snd bg (lift y)).mono_left inf_le_right).sup (L.zone_ordinary y bg A)

variable {L y bg} {U : Tree n (ι → ℂ) (n+1)} (h : L.LocalResolved bg (lift y) U)
include h

lemma LocalResolved.core_jets : L.ProfileJets bg (lift y) U.root U.centerValue := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.profile_jets he.cleared hj .rfl

lemma LocalResolved.zone_jets : L.ZoneJets bg (lift y) U.root U.centerValue := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.zone_jets he.cleared hj

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {f : B.Scalar} {c : ℝ}
local notation "η" => realCoords B.Y B.b
local notation "z" => incline B.Y B.b
include h

lemma Linked.represent_limit (hf : f ∈ (G.presented bg).ring) (hc : Tendsto f B.ranges (𝓝 c)) :
    ∃ U,D.M.LocalResolved bg z U ∧ U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧ U.centerValue z = c := by
  obtain ⟨s,hs⟩ := h.probe.bounded_limit hf (Box.bounded_of_limit hc)
  have : B.ranges.NeBot := B.hits.neBot
  rw [tendsto_nhds_unique (hs.mono_left B.ranges_le_nearby) hc] at hs
  exact h.probe.finite_value hf hs

theorem Linked.axis_partial (ht : G.AdmitsAnchors) (hu : D.M.LocalSigned bg z U)
    (he : U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) (v : B.X × B.Y)
    (hf : Scales.diff f v ∈ (G.presented bg).ring) (hc : Tendsto (Scales.diff f v) B.ranges (𝓝 c)) :
    ∃ V,D.M.LocalResolved bg z V ∧ V.centerValue z = c ∧
      D.M.SameAxis bg η V.root (D.M.forced bg (G.inputsCLM v) U.root) := by
  obtain ⟨V,hV,hf,hc⟩ := h.represent_limit hf hc
  let K := D.M.forced bg (G.inputsCLM v) U.root
  have ha := hu.tested_core (y := η)
  have hd : ∀ᶠ p in D.M.interiorFilter bg z,AnalyticAt ℂ K p := by
    filter_upwards [ha.analytic,ArcCenters.near_background (y := η) h.analytic (D.M.interiorFilter_snd bg z)] with p ha hb
    exact D.M.forced_analytic bg _ hb ha
  have hs : D.M.SameAxis bg η V.root K := fun P => h.axis ht hV.core.at_base.2.1 hd
    (hf.trans (h.signed_derivative ha he v).symm) P
  exact ⟨V,hV,hc,hs⟩

theorem Linked.wide_speed (ht : G.AdmitsAnchors) (hu : D.M.LocalSigned bg z U)
    (he : U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f) (v : B.X × B.Y)
    (hf : Scales.diff f v ∈ (G.presented bg).ring) (hc : Tendsto (Scales.diff f v) B.ranges (𝓝 c)) :
    ∀ᶠ A in atTop,Tendsto (D.M.forced bg (G.inputsCLM v) U.root) (D.M.wideFilter η bg A) (𝓝 (c:ℂ)) := by
  obtain ⟨V,hV,hc,hs⟩ := h.axis_partial ht hu he v hf hc
  have hw := hs.zone h.analytic h.symmetric (hV.signed.continued (y := η)) ((hu.continued (y := η)).forced (G.inputsCLM v) h.analytic)
  have hv := hV.zone_jets (y := η)
  filter_upwards [hw,hv.tested (y := η) h.analytic h.symmetric] with A hw hv
  rw [← hc]
  exact ((hV.core.at_base.2.2.mono_left inf_le_right).congr' (hs.origin.filter_mono inf_le_left)).sup
    ((hv.limit hV.analytic_center.continuousAt).congr' hw)

end Hilbert16.Insertion.StateGraph



