module

public import Hilbert16.Flags.StageSample
public import Hilbert16.Flags.TinyScene

@[expose] public section

/-! Comparing a protected stage with the master costs at most
the exponentially small difference on its final overlap. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p δ : ℝ} {P : L.TargetFamily m B (Y:=ι→ℂ)} {i : Fin (n+1)} {R : β → Prop}

lemma of_overlap (h : ∀ᶠ x in P.overlap A p i δ,R x) :
    ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ →
      P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p (prev i) δ → R x := by
  apply eventually_inf_principal.mp
  apply eventually_inf_principal.mp
  exact h.filter_mono (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

end Hilbert16.Flags.Layout.TargetFamily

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
local notation "J" => P.joined bg w φ U (d+2)
local notation "Y" => (fun ε u => P.scene bg (J ε u) v)
local notation "𝒵" => (m ⊓ 𝓟 (Set.ofPred fun x => z x ∈ L.targetZone (P.a x) (b x) A B p i))
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)

open Expansion
include hg hs hp hi ha hb hv hM hA h₂ hd hf hG hj

theorem Data.switched_gap :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),Decays 𝒵 (height i ∘ (Y ε (i.val+1)).point)
      (fun x => W ε 0 x (z x)-W ε (i.val+1) x (z x)) := by
  obtain ⟨t,ht,hh⟩ := ha.layer_gap hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf hG hj
  filter_upwards [taper_width.eventually hh,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  obtain ⟨C,hC⟩ := hh
  refine ⟨t,ht,C,eventually_inf_principal.mpr ?_⟩
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    TargetFamily.of_overlap hC] with x ht hC hx
  let s := fun j => σ j (d+2) x
  obtain he|⟨h₁,h₂,he,hb⟩ := ht.gap s (H x) hx hj
  · have he : W ε 0 x (z x) = W ε (i.val+1) x (z x) := he.eq_of_nhds
    rw [he,sub_self,norm_zero];positivity
  have he : W ε (i.val+1) x (z x) = s i (z x) := he.eq_of_nhds
  have hb : W ε 0 x (z x) = mixture (χ ε x i) (s i) (s (prev i)) (z x) := hb.eq_of_nhds
  have hZ : (Y ε (i.val+1)).point x = L.trialPoint bg (lift w) ((X).point x) (a i (d+2) x (z x)) :=
    (P.scene_layer bg w φ U i (d+2) v (W ε (i.val+1)) x he).trans (P.scene_trial bg w φ U i (d+2) v x)
  rw [he,hb,comp_apply,hZ]
  apply mixture_near (L.taper_range (P.a x) (b x) i ε (z x))
  · rw [sub_self,norm_zero];positivity
  rw [norm_sub_rev]
  exact hC h₁ h₂

theorem Data.protected_gap :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),(Y ε (i.val+1)).TinyMove (Y ε 0) 𝒵 i ∧ (Y ε (i.val+1)).CoordinateBudget 𝒵 i := by
  have hz : ∀ᶠ x in 𝒵,z x ∈ L.targetZone (P.a x) (b x) A B p i := eventually_inf_principal.mpr (.of_forall fun _ h => h)
  have h₀ : Tendsto id 𝒵 m := tendsto_id.mono_left inf_le_left
  have hx := ha.sampled_seed hg hs hp hi hb hv h₂ hd
  obtain ⟨S⟩ := (hx.reindex h₀).attains hg hs
  filter_upwards [ha.switched_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.sampled_stages hg hs hp hi hb hv hM hA h₂ hd hf] with ε ht ha
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := ha (i.val+1) 𝒵 h₀ (hz.mono fun _ h => Or.inr ⟨i,rfl,h⟩)
  obtain ⟨⟨R,D,hr,hR⟩,_⟩ := ha 0 𝒵 h₀ (.of_forall fun _ => Or.inl rfl)
  have hy := hU.zone S hp.outer.pos h₂ (lt_add_one _) (by linarith : p ≤ (d:ℝ)) hz
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) (hy.mono fun _ h => h.1)
  exact ⟨scene_tiny hg (hq.target_limit.congr' hQ.target) (hr.target_limit.congr' hR.target) ht,hb.large,hb.growth⟩

end Hilbert16.Flags.Layout.ArcCenters


