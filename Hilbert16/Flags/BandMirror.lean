module

public import Hilbert16.Flags.MirrorLayer
public import Hilbert16.Flags.StageSample

@[expose] public section

/-! Symmetric uncharged rows give conjugate values
of the selected roots on the two flanks. -/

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
variable (hR : RealLayers U y)
  (hr : ∀ᶠ x in m,φ x (conj (P.atHeight v x)) = conj ∘ φ x (P.atHeight v x))
local notation "G" => (fun i x t => L.trialField bg (lift w) (Tree.centerRow U i) (P.input bg T x t))
include hg hs hp hi ha hb hv hM hA h₂ hd hf

theorem Data.layer_unique : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in e δ,∀ t,
    ‖t‖ ≤ r x → G i x (z x) t = 0 → t = a i (d+2) x (z x) := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ (by linarith : p+3 ≤ (d:ℝ)) δ] with x hx t ht he
    have hp : dist (seed (K x) (d+2) (z x)+t) (seed (K x) (d+2) (z x)) ≤ |(z x).im|^((d+2)+1) := by
      rw [dist_eq_norm,add_sub_cancel_left];exact ht
    simp only [trialField,P.layer_trial,U.centerRow_last] at he
    have hh := hx.1.2.2 _ hp he
    rw [← P.layerShift_last,layerShift] at hh
    exact add_left_cancel hh
  obtain ⟨S,hS⟩ := hf i hj
  filter_upwards [ha.layer_disc hg hs hp hi hb hv hM hA h₂ (by linarith : p ≤ (d:ℝ)) hj hS] with δ hd
  filter_upwards [hd.2 0] with x hx t ht he
  exact hx.trial.injOn (mem_closedBall_zero_iff.mpr ht) (mem_closedBall_zero_iff.mpr hx.inside.le) (he.trans hx.zero.symm)

omit hM hA h₂ hd hf in
include hr hR in
lemma Data.trial_mirror : ∀ᶠ x in m,H x (conj (z x)) = conj (H x (z x)) ∧
    (∀ j,L.dep j → b x j (conj (z x)) = conj (b x j (z x))) ∧
    ∀ i t,‖t‖ ≤ r x → G i x (conj (z x)) (conj t) = conj (G i x (z x) t) := by
  have ht := (ha.provision_recedes hg hs hp.outer.profile hi hv hb 0 (d+2)).value
  have hv' : Tendsto r m (𝓝 0) := by
    refine (depth_decay hv (by omega : 0 < d+3)).congr' (.of_forall fun x => ?_)
    simp only [TargetFamily.discSize,scene,atHeight,point_im,depthRadius]
  have hu : Tendsto Prod.snd (discs m r) (𝓝 (0:ℂ)) := squeeze_zero_norm' discs.width (hv'.comp discs.base)
  have hq := (ht.comp (discs.base («r»:=r))).add (hu.smul_const (lift w))
  rw [zero_smul,add_zero] at hq
  filter_upwards [(ha.vertical hg hs hp.outer.profile hi hv).real,hr,ht.eventually hs,discs.every.mp (hq.eventually (hs.and hR))]
      with x hg hr hs hh
  have hg := seed_reflect (d:=d+2) hg
  have hw : T x (conj (z x)) = conj ∘ T x (z x) := by
    unfold provision prolong
    rw [hg,hr]
    exact move_reflect _ _ _
  refine ⟨hg,fun j hj => (congrArg (bg j) hw).trans (hs j hj),fun i t ht => ?_⟩
  obtain ⟨hs,hR⟩ := hh t ht
  simp only [trialField,input,L.joint_trial,hw,move_reflect]
  simp only [comp_apply] at hs hR
  rw [L.joint_mirror bg _ hs]
  exact hR _ i

include hr hR in
theorem Data.layer_mirror : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in e δ,
    σ i (d+2) x (conj (z x)) = conj (σ i (d+2) x (z x)) := by
  filter_upwards [ha.layer_unique hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.all_layers hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf i] with δ hu he
  filter_upwards [hu,he,(ha.trial_mirror (d:=d) hg hs hp hi hb hv hR hr).filter_mono TargetFamily.part_le] with x hu he hr
  rw [layerShift,layerShift,map_add,hr.1]
  rw [scene_input] at he
  exact congrArg _ (nearestZero.reflect he.1 he.2 hu (hr.2.2 i))

end Hilbert16.Flags.Layout.ArcCenters



