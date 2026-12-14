module

public import Hilbert16.Flags.MasterDecay
public import Hilbert16.Flags.ScalarDefect
public import Hilbert16.Flags.Drifting.PathCap

@[expose] public section

/-! Scalar estimates imply both types of small defect
for the composed analytic backgrounds. -/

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
local notation "Y" => (fun ε u => P.scene bg (J ε u) v)
local notation "𝒵" => (m ⊓ 𝓟 (Set.ofPred fun x => z x ∈ L.targetZone (P.a x) (b x) A B p i))
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
variable (hN : 2+(3+(4*2+1)+1+(k+3)*2) ≤ d+3)
local notation "b₀" => (fun ε => TargetFamily.background (Y ε 0))
open CauchyGreen
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk hN

theorem Data.switched_width : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ u,L.Protected (P.a x) (b x) A B p u (z x) →
    defectSize 1 (W ε u x) (z x) ≤ 20*|v x|^3 := by
  have hV : ∀ᶠ x in m,defectSize 1 (H x) (z x) ≤ 2*|v x|^3 := by
    filter_upwards [(ha.seed_defects hg hs hp.outer.profile hi hv (d+2) 0 3 (by omega)).bound one_pos,
      (ha.seed_defects hg hs hp.outer.profile hi hv (d+2) 1 3 (by omega)).bound one_pos] with x hu ht
    simp only [norm_norm,one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ |v x|^3)] at hu ht
    simp only [defectSize,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,two_mul]
    exact add_le_add hu ht
  filter_upwards [ha.switched_cap hg hs hp hi hb hv hM hA h₂ hd hf hk,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [hh 2 3 hN,hV,(ha.seed_recedes hg hs hp.outer.profile hi hv 2 (d+2)).smooth,
    ha.switched_axis hg hs hp hi hb hM hA h₂ hd he] with x hh hV hs hA u hu
  by_cases h₀ : v x=0
  · rw [atHeight,h₀,point_zero,defectSize_holo (hA u).1]
    positivity
  have hh := hh u hu h₀
  have he := dbar_jet_add hh.smooth hs
  change jetNorm (dbar (W ε u x-H x+H x)) (z x) ≤ _ at he
  rw [sub_add_cancel,← defectSize_one] at he
  rw [defectSize_one] at hV
  exact he.trans ((add_le_add hh.defect hV).trans_eq (by ring))

theorem Data.background_error : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ j,L.dep j →
    jetNorm (dbar (b₀ ε x j)) (z x) ≤ (‖fderiv ℂ (bg j) (lift y) (lift w)‖+1)*defectSize 1 (W ε 0 x) (z x) := by
  filter_upwards [ha.joined_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk,
    ha.switched_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε hh ht
  have hz : ∀ᶠ x in m,L.Protected (P.a x) (b x) A B p 0 (z x) := .of_forall fun _ => Or.inl rfl
  have ht := (ht 2 (by omega) 0 m le_rfl hz).smooth
  have hh := hh 2 (by omega) 0 m le_rfl hz
  refine eventually_all.mpr fun j => ?_
  by_cases hj : L.dep j
  · exact (hh.scalar_defect ht (hb.regular hv) (hg j hj)).mono fun _ h _ => h
  exact .of_forall fun _ h => (hj h).elim

include hG
theorem Data.base_thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in m,
    z x ∈ L.targetZone (P.a x) (b x) A B p i → L.baseJet (b₀ ε x) i (z x) ≤ Real.exp (-C*(X).rayValue i x) := by
  by_cases h₀ : i = 0
  · subst i
    refine .of_forall fun ε C _ => .of_forall fun x _ => ?_
    obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases 0 (fun j => jetNorm (dbar (b₀ ε x j)) (z x))
    · exact ht.trans_le (Real.exp_pos _).le
    exact (L.zero_free (le_antisymm hj (Fin.zero_le _) ▸ hd)).elim
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  let D := fun j => ‖fderiv ℂ (bg j) (lift y) (lift w)‖+1
  have ht := Real.tendsto_exp_atTop.comp (S.ray_grows i)
  filter_upwards [ha.background_error hg hs hp hi hb hv hM hA h₂ hd hf hk hN,
    ha.master_decay hg hs hp hi hb hv hM hA h₂ hd hf hk hG h₀] with ε hE hM C hC
  filter_upwards [hE,hM (C+1) (by linarith),eventually_all.mpr fun j => ht.eventually_ge_atTop (D j)] with x hE hM hC hx
  obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases i (fun j => jetNorm (dbar (b₀ ε x j)) (z x))
  · exact ht.trans_le (Real.exp_pos _).le
  refine ht.trans_le ((hE j hd).trans ((mul_le_mul (hC j) (hM hx) ?_ (Real.exp_pos _).le).trans_eq ?_))
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [comp_apply,← Real.exp_add]
  congr 1
  ring

end Hilbert16.Flags.Layout.ArcCenters

