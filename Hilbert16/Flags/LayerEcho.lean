module

public import Hilbert16.Flags.Zone.ArcDiscs
public import Hilbert16.Flags.TinyScene
public import Hilbert16.Flags.Zone.LowerCost

@[expose] public section

/-! An auxiliary sample for a single unglued stage. Only its
value at the target and the real germ are used. -/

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


def echoShift (x : β) (t : ℂ) :=
  if t.im = 0 then seed (P.equation bg w U.root φ x) d t else P.layerShift bg w φ U i d x t

def echo := P.scene bg (fun x => prolong (φ x) (lift w) (P.echoShift bg w φ U i d x)) v

lemma echo_seam (x : β) (j : Fin (n+1)) : (P.echo bg w φ U i d v).background x j ∘ ofReal =
    (P.scene bg (P.provision bg w U.root φ d) v).background x j ∘ ofReal := by
  funext t
  simp only [comp_apply,echo,scene,prolong,echoShift,ofReal_im,ite_true,provision]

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

include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.echo_same : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in e δ,
    V₀ i x (z x) = σ i (d+2) x (z x) ∧ (E i).point x = (Z i).point x := by
  filter_upwards [ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i] with δ hh
  filter_upwards [hh] with x hh
  have he : V₀ i x (z x) = σ i (d+2) x (z x) := by
    simp only [echoShift]
    split
    · rename_i h₀
      have hr : r x = 0 := by simp only [TargetFamily.discSize,scene,h₀,abs_zero,zero_pow (by omega : d+3 ≠ 0)]
      have hD : a i (d+2) x (z x) = 0 := norm_le_zero_iff.mp (hh.1.trans_eq hr)
      rw [layerShift,hD,add_zero]
    rfl
  exact ⟨he,P.scene_layer bg w φ U i (d+2) v (V₀ i) x he⟩

local notation "sub" => (fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id (e δ) m))
theorem Data.echo_sample : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ((E i).reindex (sub δ)).Sampling bg y d ∧ ((X).reindex (sub δ)).Shift ((E i).reindex (sub δ)) d := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)
  obtain ⟨⟨Q,C,hq,ht⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hX : (X).Sampling bg y d := ⟨_,_,hq.drop.drop,(ht.drop (by omega)).drop hd'⟩
  filter_upwards [ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i,
    ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ he hh
  refine (hX.reindex (sub δ)).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => (P.echo_seam bg w φ U i (d+2) v x j).eventuallyEq) (IsBigO.of_bound ‖lift w‖ ?_)
  filter_upwards [he,hh] with x he hh
  change ‖(φ x (z x) + V₀ i x (z x) • lift w) - (φ x (z x) + H x (z x) • lift w)‖ ≤ ‖lift w‖ * ‖r x‖
  dsimp only
  rw [hh.1,add_sub_add_left_eq_sub,← sub_smul,layerShift,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by unfold TargetFamily.discSize;positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left he.1 (norm_nonneg _)

theorem Data.echo_cost : ∀ᶠ δ in 𝓝[>] (0:ℝ), (E i).CoordinateBudget (e δ) i ∧ (E i).EarlierCost (e δ) i ∧
    Tendsto (E i).ord (e δ) (𝓝 (lift y)) ∧
    Tendsto (fun x => (X).speed i x*‖(E i).path i x - (X).path i x‖) (e δ) (𝓝 0) ∧
    (E i).speed i =ᶠ[e δ] (X).speed i := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [ha.echo_sample hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ h
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := h
  have ht : ∀ᶠ x in e δ,z x ∈ L.targetZone (P.a x) (b x) A B p i := TargetFamily.part_here.mono fun _ h => h.1
  have hS := S.reindex (sub δ)
  have hy := (hU.zone hS hp.outer.pos h₂ (lt_add_one _) (by linarith : p ≤ (d:ℝ)) ht).mono fun _ h => h.1
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy
  refine ⟨⟨hb.large,hb.growth⟩,hQ.earlier_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy,?_,?_,hU.speed i⟩
  · exact hq.target_limit.congr' hQ.target
  exact hU.cost hS (i:=i) (ht.mono fun _ h => h.1.2.1)

end Hilbert16.Flags.Layout.ArcCenters



