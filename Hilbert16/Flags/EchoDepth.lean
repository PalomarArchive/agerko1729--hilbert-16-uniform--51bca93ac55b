module

public import Hilbert16.Flags.DepthCost
public import Hilbert16.Flags.OverlapCharge
public import Hilbert16.Flags.LayerData

@[expose] public section

/-! On an overlap with positive cosine margin the differences
in value and antiholomorphic jets both decay exponentially. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)

variable (v : β → ℝ) (A p : ℝ) (k : ℕ)

variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))

  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "σ" => P.layerShift bg w φ U
local notation "a" => P.adjustment bg w φ U
local notation "r" => TargetFamily.discSize X (d+3)
local notation "K" => P.equation bg w U.root φ

variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
local notation "e" => TargetFamily.part X A p i
local notation "H" => (fun x => seed (K x) (d+2))
local notation "W" => (P.switched bg w φ U (d+2))
local notation "χ" => P.switches bg w φ U (d+2)
local notation "b" => TargetFamily.background X
local notation "E" => (fun j => P.echo bg w φ U j (d+2) v)
local notation "V₀" => (fun j => P.echoShift bg w φ U j (d+2))
local notation "Z" => (fun j => P.scene bg (P.layer bg w φ U j (d+2)) v)
local notation "τ" => (fun j => σ j (d+2))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
local notation "𝒪" => TargetFamily.overlap X A p i
include hg hs hp hi ha hb hv hM hA h₂ hd hf

local notation "D" => TargetFamily.depthCost X i
theorem Data.echo_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ᶠ x in e δ,
    0 < D x ∧ D x/2 ≤ (E i).depthCost i x ∧
    (u ≤ (X).depthTilt i x → u/4*D x ≤ height i ((E i).point x)) := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ h u hu
  have ht := (S.grows i).mono_left (show e δ ≤ m from TargetFamily.part_le)
  have hh := TargetFamily.shifted_depth ht h.2.2.2.2 h.2.2.2.1 (half_pos hu)
  filter_upwards [hh,h.2.2.2.2,ht.eventually_gt_atTop 0] with x hx he ht
  refine ⟨hx.1,hx.2.1,fun hb => ?_⟩
  have hp : u/2 ≤ (E i).depthTilt i x := by linarith [(abs_le.mp hx.2.2.2).1]
  have hr : 0 < (E i).speed i x := he.symm ▸ ht
  rw [TargetFamily.depth_height _ _ _ hr.ne']
  calc
    _ = (D x/2)*(u/2) := by ring
    _ ≤ _ := mul_le_mul hx.2.1 hp (half_pos hu).le ((half_pos hx.1).le.trans hx.2.1)

include hG hj
theorem Data.child_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ t > (0:ℝ),∀ᶠ x in 𝒪 δ,
    defectSize N (τ (prev i) x) (z x) ≤ Real.exp (-t*D x) := by
  filter_upwards [ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.lower_charge hg hs hp hi hb hv hM hA h₂ hd hf hG hj] with δ h hc N
  obtain ⟨t,ht,hc⟩ := hc N
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [hc,(h 1 one_pos).filter_mono (show 𝒪 δ ≤ e δ from inf_le_left)] with x hc hh
  exact hc.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh.2.1 ht.le]))

theorem Data.overlap_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ N,∃ k > (0:ℝ),∀ᶠ x in 𝒪 δ,
    u ≤ (X).depthTilt i x → DiscEstimate.DiscData N (τ i x-τ (prev i) x) (z x) (2*Real.exp (-k*D x)) := by
  obtain ⟨t,ht,hgap⟩ := ha.echo_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  have ht' := half_pos ht
  filter_upwards [hgap,ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.child_depth hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hgap hc he hp hj hs hd u hu N
  obtain ⟨s,hs,hS⟩ := hs N
  let k := min (t/2*(u/4)) s
  refine ⟨k,lt_min (by positivity) hs,?_⟩
  have h₁ : 𝒪 δ ≤ e δ := inf_le_left
  have h₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  filter_upwards [hgap.absorb ((hc.1.large i le_rfl).mono_left h₁) (half_lt_self ht),
    (hd u hu).filter_mono h₁,((he N).2 (t/2) ht'.le).filter_mono h₁,hS,
    (hp N 0).filter_mono h₁,(hj N 0).filter_mono h₂] with x hgap hd hp hj h₁ h₂ hx
  have hmain : Real.exp (-(t/2)*height i ((E i).point x)) ≤ Real.exp (-k*D x) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.1.le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hd.2.2 hx) ht'.le))
  have hnext : Real.exp (-s*D x) ≤ Real.exp (-k*D x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd.1.le)
  rw [two_mul]
  refine DiscEstimate.difference h₁.1 h₂.1 ((hgap.trans hmain).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) ?_
  exact fun j hj' => add_le_add ((defectSize_le hj').trans (hp.trans hmain)) ((defectSize_le hj').trans (hj.trans hnext))

end Hilbert16.Flags.Layout.ArcCenters

