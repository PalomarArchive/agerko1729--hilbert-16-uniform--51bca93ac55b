module

public import Hilbert16.Flags.LayerRoot
public import Hilbert16.Flags.GapTargets

@[expose] public section

/-! Adjacent exact solutions on the whole overlap
are exponentially close at the parent scale. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot Expansion Metric
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)



variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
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
  (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
local notation "Z" => (fun x => L.trialPoint bg (lift w) (TargetFamily.point X x) (a i (d+2) x (z x)))
local notation "e" => TargetFamily.overlap X A p i
include hg hs hp hi ha hb hv hM hA h₂ hd hf hG hj

theorem Data.layer_gap :
    ∃ t > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (e δ) (height i ∘ Z)
      (fun x => σ i (d+2) x (z x) - σ (prev i) (d+2) x (z x)) t := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hY := (hQ.drop (by omega)).drop hd'
  have hd₀ : p ≤ (d:ℝ) := by linarith
  obtain ⟨t,ht,h⟩ := hY.overlap_trials hr.drop.drop hg hs hM hA h₂ hG hj (lift w) hd₀
  have hj' := (prev_lt hj).trans_le (Fin.le_last i)
  obtain ⟨S,hS⟩ := hf _ hj'
  refine ⟨t,ht,?_⟩
  filter_upwards [h,ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i,
    ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd₀ hj' hS] with δ h hx hy
  obtain ⟨W,hW⟩ := h
  have h₁ := hx.filter_mono (show e δ ≤ _ from inf_le_left)
  have h₂ := (hy.2 0).filter_mono (show e δ ≤ _ from inf_le_right)
  let C := ‖DiscEstimate.gradient (c:ℂ)⁻¹‖/(1-(1/2:ℝ))
  refine ⟨C+W,?_⟩
  filter_upwards [h₁,h₂,discs.every.mp hW] with x h₁ h₂ h₃
  let u := a i (d+2) x (z x)
  let b := a (prev i) (d+2) x (z x)
  have he := h₂.trial.distance (mem_closedBall_zero_iff.mpr h₁.1) (mem_closedBall_zero_iff.mpr h₂.inside.le)
  rw [h₂.zero,sub_zero,dist_eq_norm] at he
  have hZ : L.trialField bg (lift w) (U.centerRow (prev i)) (P.input bg T x (z x)) u =
      -U.centerGap i (Z x) := by
    rw [Tree.centerGap,ite_eq_right hj,Pi.sub_apply,neg_sub,
      show U.centerRow i (Z x) = 0 from h₁.2,sub_zero]
    simp only [trialField,scene_input];rfl
  rw [hZ,norm_neg] at he
  have he' : ‖u-b‖ ≤ C * ‖U.centerGap i (Z x)‖ := he
  have hc : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := h₃ u h₁.1
  change ‖U.centerGap i (Z x)‖ ≤ Real.exp (W-t*height i (Z x)) at hh
  rw [layerShift,layerShift,add_sub_add_left_eq_sub,comp_apply,add_sub_assoc,Real.exp_add]
  exact he'.trans (mul_le_mul hc hh (norm_nonneg _) (Real.exp_pos _).le)

end Hilbert16.Flags.Layout.ArcCenters


