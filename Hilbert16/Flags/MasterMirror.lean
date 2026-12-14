module

public import Hilbert16.Flags.BandMirror

@[expose] public section

/-! Reflection symmetry is required only of the uncharged roots
that have nonzero coefficients in the interpolation. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ} {i : Fin (n+1)}
local notation "χ" => L.gates a b ε
local notation "X" => L.targetActive a b A B p
variable {s : Fin (n+1) → ℂ → ℂ} {g : ℂ → ℂ}

lemma gate_mirror (hb : ∀ j,L.dep j → b j (conj z) = conj (b j z)) : χ i (conj z) = χ i z := by
  simp only [gates,taper,taperValue,cosine,L.path_conj _ hb,conj_im,conj_re,abs_neg,neg_eq_zero,Real.cos_neg]

theorem Tapers.mirror (h : L.Tapers a b ε A B p z) (hg : g (conj z) = conj (g z))
    (hb : ∀ j,L.dep j → b j (conj z) = conj (b j z))
    (hs : ∀ i,z ∈ X i (5*ε) → s i (conj z) = conj (s i z)) :
    fullBlend χ s g 0 (conj z) = conj (fullBlend χ s g 0 z) := by
  have ht (u : ℕ) : u ≤ n+1 → (∀ j,u ≤ j.val → χ j z ≠ 1) →
      stageBlend χ s g 0 u (conj z) = conj (stageBlend χ s g 0 u z) := by
    induction u with
    | zero => exact fun _ _ => hg
    | succ u ih =>
      intro hu ht
      let i : Fin (n+1) := ⟨u,hu⟩
      have hi (he : χ i z ≠ 0) : s i (conj z) = conj (s i z) := by
        have h₁ := h.enters (i:=i) fun hh => he hh.eq_of_nhds
        exact hs i ⟨h.within _ h₁,fun j hj hh => ht _ hj ((h.gates j).inside hh).eq_of_nhds⟩
      change stageBlend χ s g 0 (i.val+1) (conj z) = conj (stageBlend χ s g 0 (i.val+1) z)
      rw [stageBlend_next _ _ _ _ _ (Nat.zero_le _),mixture,mixture,gate_mirror hb]
      by_cases hc : χ i z = 1
      · simp only [hc,one_smul,add_sub_cancel]
        exact hi (hc ▸ one_ne_zero)
      have hh := ih (by omega) fun j hj => by
        rcases hj.eq_or_lt with he|he
        · rw [show j=i by exact Fin.ext he.symm];exact hc
        exact ht _ he
      change stageBlend χ s g 0 i.val (conj z) = _ at hh
      by_cases hc : χ i z = 0
      · simp only [hc,zero_smul,add_zero];exact hh
      rw [hi hc,hh,real_smul,real_smul,map_add,map_mul,map_sub,conj_ofReal]
  exact ht _ le_rfl (fun j hj => (j.isLt.not_ge hj).elim)

end Hilbert16.Flags.Layout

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

include hR hr
theorem Data.master_mirror :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,P.joined bg w φ U (d+2) ε 0 x (conj (z x)) =
      conj ∘ P.joined bg w φ U (d+2) ε 0 x (z x) := by
  have hL := eventually_all.mpr fun j => ha.layer_mirror (i:=j) hg hs hp hi hb hv hM hA h₂ hd hf hR hr
  filter_upwards [taper_width.eventually hL,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    ha.trial_mirror (d:=d) hg hs hp hi hb hv hR hr,hr,eventually_all.mpr fun j => eventually_inf_principal.mp (hh j)]
      with x ht hs hr hh
  have hW : W ε 0 x (conj (z x)) = conj (W ε 0 x (z x)) := ht.mirror hs.1 hs.2.1 hh
  unfold joined prolong
  rw [hW,hr,move_reflect]

end Hilbert16.Flags.Layout.ArcCenters


