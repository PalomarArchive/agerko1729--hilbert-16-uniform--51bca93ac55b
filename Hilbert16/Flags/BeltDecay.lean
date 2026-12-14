module

public import Hilbert16.Flags.OverlapDisc
public import Hilbert16.Flags.DepthCap
public import Hilbert16.Flags.ThickCap

@[expose] public section

/-! The interpolated scalar defect is exponentially damped
at every junction of positive index. -/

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

  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+4 ≤ (d:ℝ))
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
include hG hj hk

local notation "C₀" => (fun ε x => mixture (χ ε x i) (τ i x) (τ (prev i) x))
local notation "ℬ" => TargetFamily.belt X i

theorem Data.belt_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ s > (0:ℝ),∀ᶠ x in ℬ ε,
    defectSize 1 (C₀ ε x) (z x) ≤ Real.exp (-s*D x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [taper_width.eventually (ha.overlap_disc hg hs hp hi hb hv hM hA h₂ hd hf hk hG hj),
    taper_width.eventually (ha.child_depth hg hs hp hi hb hv hM hA h₂ hd' hf hG hj),
    taper_width.eventually (ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd' hf (i:=prev i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hD hC hS he
  obtain ⟨t,ht,hD⟩ := hD (ε/4) (div_pos he.1 (by norm_num)) 2
  obtain ⟨u,hu,hC⟩ := hC 1
  let s := min (t/4) (u/2)
  have hpos : 0 < s := lt_min (by positivity) (by positivity)
  have ht' : s ≤ t/4 := min_le_left _ _
  have hu' : s ≤ u/2 := min_le_right _ _
  refine ⟨s,hpos,?_⟩
  have hB := TargetFamily.belt_prop (P:=X) (i:=i) (ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he)
  have h₀ : ℬ ε ≤ m := TargetFamily.belt_le
  have h₁ : ℬ ε ≤ 𝒪 (5*ε) := le_inf (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.1)))
    (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.2.1 hj)))
  let R := S.reindex (tendsto_id.mono_left h₀)
  have hw : ∀ᶠ x in ℬ ε,|((X).place x).im| * (X).speed i x ≤ 2 := hB.mono fun _ h => h.1.1.1.2.1
  have hcap := R.depth_cap (i:=i) hw (k+3) 2 ht
  filter_upwards [hB,hcap,hD.filter_mono h₁,hC.filter_mono h₁,(hS 1 0).filter_mono (h₁.trans inf_le_right),
    ha.gate_cap hg hs hp hi hb hv hM hA h₂ (d:=d) (i:=i) he 2,
    R.depth_absorb (i:=i) hw 16 9 hpos,R.depth_absorb (i:=i) hw 2 0 hpos,
    (R.depth_grows (i:=i) hw).eventually_gt_atTop 0] with x hB hcap hD hC hS hG hF h₂ hd
  have hH := hB.2.2.2.1
  have hV : ((X).place x).im = v x := point_im _ _
  have hF : 16/|v x|^9 ≤ Real.exp (s*D x) := hV ▸ hF hH
  have h₂ : 2 ≤ Real.exp (s*D x) := by
    have hu := h₂ hH
    rw [pow_zero,div_one] at hu
    exact hu
  have hcap : JetCap 2 (τ i x-τ (prev i) x) (z x) (Real.exp (-(t/2)*D x)) := hcap hH _ (fun w hw =>
    hD hB.2.2.1.1 w (hV ▸ hw))
  have hdecay (q : ℝ) (hq : 2*s ≤ q) : Real.exp (s*D x)*Real.exp (-q*D x) ≤ Real.exp (-s*D x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    change 0 < D x at hd
    nlinarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have hu := (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-u*D x)).le).trans (hdecay u (by linarith))
  have ht := (mul_le_mul_of_nonneg_right hF (Real.exp_pos (-(t/2)*D x)).le).trans (hdecay (t/2) (by linarith))
  rw [defectSize_one] at hC ⊢
  refine (hG.mix_defect hcap hS.1).trans ?_
  change _+8*(|v x|^9)⁻¹*Real.exp (-(t/2)*D x) ≤ _
  rw [div_eq_mul_inv] at ht
  linarith

end Hilbert16.Flags.Layout.ArcCenters


