module

public import Hilbert16.Flags.BeltDecay
public import Hilbert16.Flags.MasterActive
public import Hilbert16.Flags.StageGap

@[expose] public section

/-! A finite exponential rate in every active logarithm
holds for the uncharged scalar master. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags

lemma defectSize_congr {s t : ℂ → ℂ} {z : ℂ} (h : s =ᶠ[𝓝 z] t) (N : ℕ) :
    defectSize N s z = defectSize N t z := by
  have he : CauchyGreen.dbar s =ᶠ[𝓝 z] CauchyGreen.dbar t := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [CauchyGreen.dbar,CauchyGreen.dbar,hw.fderiv_eq]
  exact Finset.sum_congr rfl fun j _ => congrArg norm (he.iteratedFDeriv ℝ j).eq_of_nhds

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

local notation "Q" => (fun ε x => defectSize 1 (W ε 0 x) (z x))
local notation "P₀" => (fun x => Real.exp (-(TargetFamily.rayValue X i x)))

theorem Data.high_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in m,
    Highest (χ ε x) (z x) i → Q ε x ≤ Real.exp (-t*D x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  filter_upwards [ha.belt_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG hj,
    taper_width.eventually (ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)),
    taper_width.eventually (ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd' hf (i:=i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he hd hu
  obtain ⟨t,ht,hh⟩ := hh
  have hp' : 0 < ε/4 := div_pos hu.1 (by norm_num)
  have hc : 0 < (ε/4)/4 := by positivity
  refine ⟨t,ht,?_⟩
  filter_upwards [ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) hu,
    eventually_inf_principal.mp hh,eventually_inf_principal.mp (he (ε/4) hp'),
    eventually_inf_principal.mp ((hd 1).2 (t/((ε/4)/4)) (by positivity))] with x hx hh he hd h
  let s := fun j => τ j x
  by_cases hχ : χ ε x i =ᶠ[𝓝 (z x)] 1
  · have hm : W ε 0 x =ᶠ[𝓝 (z x)] τ i x := h.inner s (H x) 0 (Nat.zero_le _) hχ
    have hZ := hx.highest h
    have hb := (he hZ.2).2.2 hZ.1.2
    change defectSize 1 (W ε 0 x) _ ≤ _
    rw [defectSize_congr hm]
    refine (hd hZ.2).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hb (div_pos ht hc).le
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
    linarith
  have hm : W ε 0 x =ᶠ[𝓝 (z x)] mixture (χ ε x i) (s i) (s (prev i)) := by
    have hm := hx.mixture_at s (H x) h (Nat.zero_le _)
    rwa [lowerField,ite_eq_right hj] at hm
  exact (defectSize_congr hm _).trans_le (hh ⟨h,hχ⟩)

theorem Data.master_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,
    z x ∈ L.targetZone (P.a x) (b x) A B p i → Q ε x ≤ Real.exp (-C*(X).rayValue i x) := by
  have hd' : p+3 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ j,i ≤ j → ∃ t>0,∀ᶠ x in m,Highest (χ ε x) (z x) j → Q ε x ≤ Real.exp (-t*(X).depthCost j x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : i ≤ j
    · have hu := ((Fin.pos_iff_ne_zero.mpr hj).trans_le h).ne'
      exact (ha.high_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG hu).mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [hh,taper_width.eventually (ha.child_depth hg hs hp hi hb hv hM hA h₂ hd' hf hG hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh hc he C hC
  have ht (j : Fin (n+1)) (hj : i ≤ j) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ x in m,z x ∈ L.targetActive (P.a x) (b x) A B p j (5*ε) →
        Real.exp (-t*(X).depthCost j x) ≤ Real.exp (-C*(X).rayValue i x) := by
    have h₀ : Tendsto id ((X).part A p j (5*ε)) m := tendsto_id.mono_left TargetFamily.part_le
    have hw := (TargetFamily.part_here (P:=X) (A:=A) (p:=p) (i:=j) (δ:=5*ε)).mono fun _ h => h.1.1.2.1
    exact eventually_inf_principal.mp ((S.reindex h₀).thin_depth hj hw ht hC)
  have hT := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  have hu : ∀ᶠ x in m,∀ j,i ≤ j → Highest (χ ε x) (z x) j → Q ε x ≤ Real.exp (-C*(X).rayValue i x) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : i ≤ j
    · obtain ⟨t,hp,hh⟩ := hh j h
      filter_upwards [hh,ht _ h _ hp,hT] with x hh ht hT _ h
      exact (hh h).trans (ht (hT.highest h).2)
    exact .of_forall fun _ h' => (h h').elim
  obtain ⟨t,hp,hc⟩ := hc 1
  filter_upwards [hT,hu,TargetFamily.of_overlap hc,ht i le_rfl _ hp] with x hT hu hc ht hz
  obtain ⟨h₁,h₂,hm⟩|⟨j,hj,hm⟩ := hT.master (fun j => τ j x) (H x) hj hz
  · exact (defectSize_congr hm _).trans_le ((hc h₁ h₂).trans (ht h₁))
  exact hu j hj hm

end Hilbert16.Flags.Layout.ArcCenters

