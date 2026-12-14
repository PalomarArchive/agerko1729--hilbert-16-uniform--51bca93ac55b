module

public import Hilbert16.Flags.LayerRoot
public import Hilbert16.Flags.JetHeight
public import Hilbert16.Flags.RecedingArc

@[expose] public section

/-! On the active region the value and all required
antiholomorphic defects of the correction are small. -/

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

local notation "s" => σ i (d+2)
local notation "e" => TargetFamily.part X A p i
include hg hs hp hi ha hb hv hM hA h₂ hd hf

theorem Data.layer_defects : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,∀ᶠ x in e δ,
    ContDiffAt ℝ (N+1:ℕ) (s x) (z x) ∧
    ∀ j ≤ N,‖iteratedFDeriv ℝ j (CauchyGreen.dbar (s x)) (z x)‖ ≤ |v x|^q := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ N q => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ hd δ] with x hx
    refine ⟨hx.2.restrictScalars.contDiffAt,fun j _ => ?_⟩
    rw [DiscEstimate.no_defect hx.2,norm_zero];positivity
  obtain ⟨S,hS⟩ := hf i hj
  have hd₀ : p ≤ (d:ℝ) := by linarith
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  filter_upwards [ha.layer_jets hg hs hp hi hb hv hM hA h₂ hd₀ hj hS,
    ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd₀ hj hS,TestPath.small_parameters one_pos] with δ hg' he hδ N q
  obtain ⟨h₁,t,ht,h₂'⟩ := hg'.2 N
  filter_upwards [h₁.regular,h₂',(he.1 0).site.costs t ht q,hQ.active_height hr hg hs hM hA h₂ hδ hj] with x hx hD hC hh
  have he := hD.height hh hj.ne q hC
  change _ ≤ |(z x).im|^q at he
  rw [show (z x).im = v x from point_im _ _] at he
  exact ⟨hx,fun j hj => (Finset.single_le_sum (f:=fun k => ‖iteratedFDeriv ℝ k (CauchyGreen.dbar (s x)) (z x)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans he⟩

theorem Data.layer_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+q ≤ d+3 → ∀ᶠ x in e δ,
    DiscEstimate.DiscData N (a i (d+2) x) (z x) (2*|v x|^q) := by
  filter_upwards [ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i] with δ hD hN N q hq
  have h₀ : e δ ≤ m := TargetFamily.part_le
  have ht : ∀ᶠ x in m,∀ j ∈ Finset.Iic N,
      ‖iteratedFDeriv ℝ j (CauchyGreen.dbar (seed (K x) (d+2))) (z x)‖ ≤ |v x|^q := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    filter_upwards [(ha.seed_defects hg hs hp.outer.profile hi hv (d+2) j q (by omega)).bound one_pos] with x hx
    simpa only [norm_norm,one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ |v x|^q)] using hx
  filter_upwards [hD N q,hN,ht.filter_mono h₀,(ha.seed_recedes hg hs hp.outer.profile hi hv (N+1) (d+2)).smooth.filter_mono h₀,
    (hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)).filter_mono h₀] with x hx he ht hR hu
  have ha : a i (d+2) x = s x - seed (K x) (d+2) := by funext t; simp [layerShift]
  rw [ha,two_mul]
  refine DiscEstimate.difference hx.1 hR ?_ (fun j hj => add_le_add (hx.2 j hj) (ht j (Finset.mem_Iic.mpr hj)))
  have hh := he.1
  rw [ha,Pi.sub_apply] at hh
  have hp : r x = |v x|^(d+3) := by simp only [TargetFamily.discSize,scene,atHeight,point_im]
  rw [hp] at hh
  exact (hh.trans (pow_le_pow_of_le_one (abs_nonneg _) hu (by omega))).trans (le_add_of_nonneg_right (by positivity))

end Hilbert16.Flags.Layout.ArcCenters


