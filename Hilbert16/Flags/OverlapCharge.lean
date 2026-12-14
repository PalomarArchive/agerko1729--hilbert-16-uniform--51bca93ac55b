module

public import Hilbert16.Flags.LayerDamping

@[expose] public section

/-! The lower defect retains a positive exponential gain
on the entire side of the parent. -/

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
include hG hj

theorem Data.echo_gap : ∃ t > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (𝒪 δ) (height i ∘ (E i).point)
    (fun x => τ i x (z x) - τ (prev i) x (z x)) t := by
  obtain ⟨t,ht,hh⟩ := ha.layer_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  refine ⟨t,ht,?_⟩
  filter_upwards [hh,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hh he
  obtain ⟨C,hC⟩ := hh
  refine ⟨C,?_⟩
  filter_upwards [hC,he.filter_mono (show 𝒪 δ ≤ e δ from inf_le_left)] with x hx he
  rw [comp_apply,he.2,scene_trial]
  exact hx

theorem Data.echo_tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ),(E i).TinyMove (E (prev i)) (𝒪 δ) i := by
  obtain ⟨t,ht,hh⟩ := ha.echo_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  filter_upwards [hh,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i)] with δ hh h₁ h₂ h₃ h₄
  have ht₁ : 𝒪 δ ≤ e δ := inf_le_left
  have ht₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  obtain ⟨C,hC⟩ := hh
  refine scene_tiny hg (h₃.2.2.1.mono_left ht₁) (h₄.2.2.1.mono_left ht₂) ⟨t,ht,C,?_⟩
  filter_upwards [hC,h₁.filter_mono ht₁,h₂.filter_mono ht₂] with x hC h₁ h₂
  rw [h₁.1,h₂.1,norm_sub_rev]
  exact hC

theorem Data.lower_charge : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ t > (0:ℝ),∀ᶠ x in 𝒪 δ,
    defectSize N (τ (prev i) x) (z x) ≤ Real.exp (-t*(E i).depthCost i x) := by
  filter_upwards [ha.echo_tiny hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hh hD hC N
  have ht₁ : 𝒪 δ ≤ e δ := inf_le_left
  have ht₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,hD⟩ := (hD N).1
  obtain ⟨s,hs,hE⟩ := (hC.2.1.mono ht₁).charge hj (by positivity : 0 < t/8)
  refine ⟨s,hs,?_⟩
  filter_upwards [hh.covers (hC.1.mono ht₁),hD.filter_mono ht₂,hE] with x hx hh he
  exact he _ (hx.2.jet (prev_lt hj).le ht.le hh)

end Hilbert16.Flags.Layout.ArcCenters


