module

public import Hilbert16.Flags.LayerEcho
public import Hilbert16.Flags.EchoPrices
public import Hilbert16.Flags.JetHeight

@[expose] public section

/-! Antiholomorphic errors are controlled both by explicit
compensated costs and by any fixed exponential at their own level. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags

def defectSize (N : ℕ) (F : ℂ → ℂ) (t : ℂ) := ∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j (CauchyGreen.dbar F) t‖

lemma defectSize_holo {F : ℂ → ℂ} {t : ℂ} (h : AnalyticAt ℂ F t) (N : ℕ) : defectSize N F t = 0 := by
  simp [defectSize,DiscEstimate.no_defect h]

lemma defectSize_le {F : ℂ → ℂ} {t : ℂ} {N k : ℕ} (h : k ≤ N) :
    ‖iteratedFDeriv ℝ k (CauchyGreen.dbar F) t‖ ≤ defectSize N F t :=
  Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j (CauchyGreen.dbar F) t‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

lemma defectSize_one (F : ℂ → ℂ) (t : ℂ) : defectSize 1 F t = CauchyGreen.jetNorm (CauchyGreen.dbar F) t := by
  simp [defectSize,Finset.sum_range_succ,CauchyGreen.jetNorm]

end Hilbert16.Flags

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


theorem Data.echo_damping : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,
    (∃ t>0,∀ᶠ x in e δ,L.JetDamped i ((E i).point x) t (defectSize N (τ i x) (z x))) ∧
    ∀ C : ℝ,0 ≤ C → ∀ᶠ x in e δ,defectSize N (τ i x) (z x) ≤ Real.exp (-C*height i ((E i).point x)) := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ N => ?_
    have he := (ha.last_layer hg hs hp hi hb hv h₂ hd δ).mono fun _ h => defectSize_holo h.2 N
    refine ⟨⟨1,one_pos,?_⟩,fun C _ => he.mono fun _ h => h.trans_le (Real.exp_pos _).le⟩
    filter_upwards [he] with x he
    rw [he]
    exact .zero
  obtain ⟨S,hS⟩ := hf _ hj
  have hd' : p ≤ (d:ℝ) := by linarith
  filter_upwards [ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd' hj hS,
    ha.layer_jets hg hs hp hi hb hv hM hA h₂ hd' hj hS,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hE hD ht N
  obtain ⟨_,t,hs,hh⟩ := hD.2 N
  let Y := fun x => L.aroundPoint bg (lift w) (P.a x) (φ x) (z x,τ i x (z x))
  have hY : (E i).point =ᶠ[e δ] Y := by
    filter_upwards [ht] with x ht
    rw [ht.2,scene_input,input,P.layer_eq]
    rfl
  refine ⟨⟨t,hs,?_⟩,fun C hC => ?_⟩
  · filter_upwards [hh,hY] with x hh he
    rw [he];exact hh
  filter_upwards [hh,hY,(hE.1 0).site.costs t hs C] with x hh he hK
  rw [he]
  refine (hh.exponential hK).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC)
  change ((Y x).1 i).re ≤ 1+((Y x).1 i).re+costHeight i (z x)
  have hcost : 0 ≤ costHeight i (z x) := by
    rw [costHeight,ite_eq_right hj.ne]
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith

end Hilbert16.Flags.Layout.ArcCenters

