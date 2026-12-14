module

public import Hilbert16.Flags.StageRecedes

@[expose] public section

/-! Real compatibility and analyticity of all glued stages. -/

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

local notation "J" => P.joined bg w φ U (d+2)
include hg hs hp hi ha hb hM hA h₂ hd

lemma Data.switched_axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,∀ u,AnalyticAt ℂ (W ε u x) (P.u x:ℂ) ∧
      W ε u x ∘ ofReal =ᶠ[𝓝 (P.u x)] along (K x) := by
  let v' := fun _ : β => (0:ℝ)
  have hV : Tendsto v' m (𝓝 0) := tendsto_const_nhds
  obtain ⟨g,hg'⟩ := ha.branch hg hs hp.outer.profile hi
  have ht := ha.tapers hg hs hp.outer.profile hi hV hb hM hA h₂ (by omega : 0 < d+2) he
  have hL := ha.last_layer hg hs hp hi hb hV h₂ (by linarith : p+3 ≤ (d:ℝ)) (5*ε)
  filter_upwards [ht,eventually_inf_principal.mp hL,Corrects.agrees hg hs hp.outer.profile ha hg'] with x ht hL hh u
  have hx : P.atHeight v' x = (P.u x:ℂ) := point_zero _
  have hu := ht.axis (point_im _ 0) (fun i => σ i (d+2) x) (H x)
  have he : W ε u x =ᶠ[𝓝 (P.atHeight v' x)] σ (Fin.last n) (d+2) x := hu.2 u
  have hl := (hL hu.1).2
  rw [hx] at he hl
  refine ⟨hl.congr he.symm,?_⟩
  rw [P.layerShift_last] at he
  exact (he.comp_tendsto continuous_ofReal.continuousAt.tendsto).trans (hh.agreesAt _)

lemma Data.joined_axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,∀ u,AnalyticAt ℂ (J ε u x) (P.u x:ℂ) ∧
      J ε u x ∘ ofReal =ᶠ[𝓝 (P.u x)] T x ∘ ofReal := by
  filter_upwards [ha.switched_axis hg hs hp hi hb hM hA h₂ hd he,ha.analytic] with x hh ht u
  refine ⟨ht.add ((hh u).1.smul analyticAt_const),?_⟩
  filter_upwards [(hh u).2] with t h
  unfold joined provision
  simp only [comp_apply,prolong,seed_axis]
  exact congrArg (fun τ => φ x t + τ • lift w) h

end Hilbert16.Flags.Layout.ArcCenters


