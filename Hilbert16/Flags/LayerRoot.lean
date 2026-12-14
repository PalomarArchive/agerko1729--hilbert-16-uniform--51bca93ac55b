module

public import Hilbert16.Flags.LayerExposure
public import Hilbert16.Flags.CentreGap

@[expose] public section

/-! On the highest level the selected zero agrees
with the analytic solution based at the real branch. -/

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



lemma layerShift_last (x : β) : P.layerShift bg w φ U (Fin.last n) d x =
    solveAt (P.equation bg w U.root φ x) d := by
  funext z
  unfold layerShift adjustment nearest solveAt
  rw [U.centerRow_last]
  refine congrArg _ (congrArg nearestZero (funext fun t => ?_))
  rw [trialField,P.layer_trial];rfl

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
include hg hs hp hi ha hb hv h₂ hd

theorem Data.last_layer (δ : ℝ) :
    ∀ᶠ x in (X).part A p (Fin.last n) δ,SafeAt (K x) (d+2) (z x) ∧
      AnalyticAt ℂ (σ (Fin.last n) (d+2) x) (z x) := by
  let e := (X).part A p (Fin.last n) δ
  have hh : Tendsto id e m := tendsto_id.mono_left TargetFamily.part_le
  let R := P.reindex hh
  have hh' : R.Zoned bg w U.root φ v A p (d+2) := TargetFamily.part_here.mono fun x hx => hx.1
  have hd' : p+5 ≤ ((d+2:ℕ):ℝ) := by push_cast;linarith
  have h₁ := (ha.reindex hh).admitted hg hs hp.outer (hb.reindex hh) (hv.comp hh) h₂ (show p+4 ≤ ((d+2:ℕ):ℝ) by linarith) hh' hi
  have h₂ := (ha.reindex hh).side_holomorphic hg hs hp.outer hi (hb.reindex hh) (hv.comp hh) h₂ hd' hh'
  filter_upwards [h₁.safe,h₂] with x h₁ h₂
  rw [P.layerShift_last];exact ⟨h₁,h₂.1⟩

include hM hA in
theorem Data.all_layers (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (X).part A p i δ,‖a i (d+2) x (z x)‖ ≤ r x ∧
      L.trialField bg (lift w) (U.centerRow i) ((X).point x) (a i (d+2) x (z x)) = 0 := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ hd δ] with x hx
    obtain ⟨hh,he,_⟩ := hx.1
    rw [← P.layerShift_last,dist_eq_norm,layerShift,add_sub_cancel_left] at hh
    refine ⟨hh.trans (half_le_self (by positivity)),?_⟩
    rw [trialField,P.scene_input,P.layer_trial,U.centerRow_last]
    rw [← P.layerShift_last] at he
    exact he
  obtain ⟨S,hS⟩ := hf i hj
  filter_upwards [ha.layer_disc hg hs hp hi hb hv hM hA h₂ (by linarith : p ≤ (d:ℝ)) hj hS] with δ hδ
  filter_upwards [hδ.2 0] with x hx
  rw [P.scene_input]
  exact ⟨hx.inside.le,hx.zero⟩

end Hilbert16.Flags.Layout.ArcCenters

