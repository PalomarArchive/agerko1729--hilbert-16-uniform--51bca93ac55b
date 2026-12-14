module

public import Hilbert16.Flags.StageSelection
public import Hilbert16.Flags.TaperSeed
public import Hilbert16.Flags.LayerRecedes
public import Hilbert16.Flags.LayerGap

@[expose] public section

/-! The master displacement uses all switches. Level i+1
uses the unblended solution i out to its own side. -/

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
def switches (ε : ℝ) (x : β) :=
  L.gates (P.a x) (fun j => bg j ∘ P.provision bg w U.root φ d x) ε

def switched (ε : ℝ) (u : ℕ) (x : β) := fullBlend (P.switches bg w φ U d ε x)
  (fun i => P.layerShift bg w φ U i d x) (seed (P.equation bg w U.root φ x) d) u

def joined (ε : ℝ) (u : ℕ) (x : β) := prolong (φ x) (lift w) (P.switched bg w φ U d ε u x)

lemma taper_width : Tendsto (fun t : ℝ => 5*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul 5
    rw [mul_zero] at h;exact h
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos (by norm_num : (0:ℝ)<5) ht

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

local notation "H" => (fun x => seed (K x) (d+2))
local notation "W" => (P.switched bg w φ U (d+2))
local notation "b" => TargetFamily.background X
include hg hs hp hi ha hb hv hM hA h₂ hd hf

theorem Data.switched_near : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ u,L.Protected (P.a x) (b x) A B p u (z x) →
    ‖W ε u x (z x) - H x (z x)‖ ≤ |v x|^(d+3) := by
  have ht := taper_width.eventually (eventually_all.mpr (ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε ht he
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he,
    eventually_all.mpr fun j => eventually_inf_principal.mp (ht j)] with x hx ht u hu
  refine hx.near (fun i => σ i (d+2) x) (H x) (by positivity) (fun j hj => ?_) hu
  have hh := (ht j hj).1
  simp only [TargetFamily.discSize,scene,atHeight,point_im] at hh
  rw [layerShift,add_sub_cancel_left]
  exact hh

omit hf hd in
theorem Data.switched_own {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (i : Fin (n+1)) :
    ∀ᶠ x in (X).part A p i (ε/4),W ε (i.val+1) x =ᶠ[𝓝 (z x)] σ i (d+2) x := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he] with x h hi
  exact h.own _ _ hi

end Hilbert16.Flags.Layout.ArcCenters


