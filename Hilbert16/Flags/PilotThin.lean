module

public import Hilbert16.Flags.PilotDrift
public import Hilbert16.Flags.MasterDensity

@[expose] public section

/-! Transfer the finite-rate defect estimate on the predicted
sides to the actual master geometry. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
local notation "R" => P.sweep W
local notation "v" => (im ∘ (Prod.snd : β × ℂ → ℂ))
local notation "X" => P.original W bg w F d
local notation "Y" => P.stages W bg w F d
local notation "μ" => P.points W
local notation "b" => P.background bg w F d
local notation "s" => P.input bg w F d
local notation "b'" => (fun x j => bg j ∘ P.draft bg w F d x)
include H hr
open CauchyGreen

variable {R₀ q : ℝ} (hR : R₀+1 ≤ B) (hw : 2 ≤ W) (hq : 2 ≤ q) (hp : q < p)
include hR hw
lemma side_strip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ i z,L.FirstSector (P.a x) (b ε 0 x) R₀ 2 i z → z ∈ P.strip W x := by
  obtain ⟨D,_,hh⟩ := P.drifting W H hr hR hw
  filter_upwards [hh] with ε hh
  filter_upwards [hh,P.far.eventually (eventually_all.mpr (L.drift_slab R₀ W D hw)),
    P.far.eventually (L.drift_rates R₀ W D)] with x hh hs hr i z hz
  have ht := (hr _ hh.1 _ hz.1 i).1
  have hd : 0 < L.rate (P.a x) (b ε 0 x) i z.re := by unfold rate;linarith [ht.large,ht.lower]
  have ht := (hs i _ hh.1 _ hz.1 _ ((le_div_iff₀ hd).mpr hz.2.1)).1
  rw [point_re_im] at ht
  exact P.strip_of_window W hR ht

include hq hp
theorem thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,L.ThinDrift (P.a x) (b ε 0 x) A R₀ q C := by
  obtain ⟨_,_,hp'⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ht := eventually_all.mpr fun i => (P.equipped W).1.base_thin (i:=i) H.analytic H.conj_bg hp' H.real_in
    (P.equipped W).2 (P.height W) H.fixed H.enough hr.low hr.room H.freeze hk H.gap hN
  rw [P.target W] at ht
  filter_upwards [P.side_strip W H hr hR hw,P.original_zone W H hr hq hp,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),ht] with ε hs hz he ht C hC
  have hh := eventually_all.mpr fun i => ht i C hC
  filter_upwards [hs,(P.every W).mp hh,(P.every W).mp hz,(P.every W).mp (P.seam_rule W H hr he)] with x hs hh hz hE i z hi
  have h := hs i z hi.1
  have hz := hz z h i ⟨⟨h.1,hi.1.2⟩,hi.2⟩
  have ht := hh z h i hz
  change L.baseJet (b ε 0 x) i z ≤ Real.exp (-C*(X).rayValue i (x,z)) at ht
  rw [TargetFamily.rayValue,original_place] at ht
  rw [(hE z h 0 i).eq_of_nhds,← neg_mul]
  exact ht

end Pilot
end Hilbert16.Flags.Layout

