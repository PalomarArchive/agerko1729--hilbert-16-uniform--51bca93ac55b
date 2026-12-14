module

public import Hilbert16.Flags.DeckBounds
public import Hilbert16.Flags.PilotThin

@[expose] public section

/-! The smooth master and its background satisfy the hypotheses
for correction of the phase and both side functions. -/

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

open CauchyGreen
variable {W R₀ : ℝ}
local notation "F" => (D.pilot B y)
local notation "μ" => (Pilot.points (D.pilot B y) W)
variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H

variable (hR : R₀+1 ≤ B) (hw : 2 ≤ W)
include hR hw

theorem Data.drifting : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ K ≥ (0:ℝ),∀ᶠ x in m,
    L.Drifting (D.a x) (b ε 0 x) R₀ W K ∧ L.WideDecay (D.a x) (b ε 0 x) R₀ W K := by
  have hμ : μ ≤ Ω := strips
  filter_upwards [H.symmetric,H.bounds,H.master_jets,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)]
    with ε hs hb h₀ he
  obtain ⟨K,hD,hb⟩ := hb
  refine ⟨K,hD,?_⟩
  have ha := H.axis he
  have hg := ArcCenters.near_background H.analytic h₀.value
  have hd := D.far.eventually (eventually_all.mpr (L.drift_slab R₀ W K le_rfl))
  filter_upwards [((F).every W).mp (hs.filter_mono hμ),((F).every W).mp (hb.filter_mono hμ),((F).every W).mp (ha.filter_mono hμ),((F).every W).mp (hg.filter_mono hμ),hd] with x hs hb ha hg hd
  let c := b ε 0 x
  have hD' : L.Drifting (D.a x) c R₀ W K := by
    refine ⟨by linarith,fun u hu i hi => ?_,fun z hz => hs _ ((F).strip_of_window W hR hz),
      fun z hz i hi => (hb _ ((F).strip_of_window W hR hz) i hi).1,
      fun z hz i hi => (hb _ ((F).strip_of_window W hR hz) i hi).2.1⟩
    have h : (u:ℂ) ∈ (F).strip W x := ⟨by simpa using (show -B ≤ u by linarith),by simp;linarith⟩
    exact (hg u h i hi).comp_of_eq ((ha u h 0).1) rfl
  refine ⟨hD',fun i z hz => ?_⟩
  have h := (hd i _ hD' _ hz.1 _ hz.2).1
  rw [point_re_im] at h
  obtain he|⟨j,hj,hj',he⟩ := L.biggest_cases i (fun j => ‖dbar (c j) z‖)
  · exact he.trans_le (mul_nonneg hD (by positivity))
  exact he.trans_le (hb _ ((F).strip_of_window W hR h) j hj').2.2


lemma Data.side_strip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ i z,L.FirstSector (D.a x) (b ε 0 x) R₀ 2 i z → z ∈ (F).strip W x := by
  filter_upwards [H.drifting hR hw] with ε hh
  obtain ⟨K,_,hh⟩ := hh
  filter_upwards [hh,D.far.eventually (eventually_all.mpr (L.drift_slab R₀ W K hw)),
    D.far.eventually (L.drift_rates R₀ W K)] with x hh hs hr i z hz
  have ht := (hr _ hh.1 _ hz.1 i).1
  have hd : 0 < L.rate (D.a x) (b ε 0 x) i z.re := by unfold rate;linarith [ht.large,ht.lower]
  have ht := (hs i _ hh.1 _ hz.1 _ ((le_div_iff₀ hd).mpr hz.2.1)).1
  rw [point_re_im] at ht
  exact (F).strip_of_window W hR ht

theorem Data.thin {q : ℝ} (hq : 2 ≤ q) (hp : q < p) : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,L.ThinDrift (D.a x) (b ε 0 x) A R₀ q C := by
  have hμ : μ ≤ Ω := strips
  have ht := eventually_all.mpr fun i => H.base_thin (i:=i)
  filter_upwards [H.side_strip hR hw,H.original_zone hq hp,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),ht] with ε hs hz he ht C hC
  have hh := eventually_all.mpr fun i => ht i C hC
  filter_upwards [hs,((F).every W).mp (hh.filter_mono hμ),((F).every W).mp (hz.filter_mono hμ),((F).every W).mp ((H.seam_rule he).filter_mono hμ)] with x hs hh hz hE i z hi
  have h := hs i z hi.1
  have hz := hz z h i ⟨⟨h.1,hi.1.2⟩,hi.2⟩
  have ht := hh z h i hz
  change L.baseJet (b ε 0 x) i z ≤ Real.exp (-C*(X).rayValue i (x,z)) at ht
  change _ ≤ Real.exp (-C*L.realPath (D.a x) (b₀ x) i z.re) at ht
  rw [(hE z h 0 i).eq_of_nhds,← neg_mul]
  exact ht

end Deck
end Hilbert16.Flags.Layout


