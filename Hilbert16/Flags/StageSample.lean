module

public import Hilbert16.Flags.StageAxis
public import Hilbert16.Flags.Sampling

@[expose] public section

/-! Each unglued stage can be sampled by the original
independent calculus with the order of the real jets fixed. -/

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

include hg hs hp hi ha hb hv h₂ hd

lemma Data.sampled_seed : (X).Sampling bg y d := by
  obtain ⟨⟨Q,C,hq,ht⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have h : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith [h₂])
  exact ⟨_,_,hq.drop.drop,(ht.drop (by omega)).drop h⟩

include hM hA h₂ hf
theorem Data.sampled_stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ (u : ℕ) (s : Filter β) (hs₀ : Tendsto id s m),(∀ᶠ x in s,L.Protected (P.a x) (b x) A B p u (z x)) →
      ((Y ε u).reindex hs₀).Sampling bg y d ∧ ((X).reindex hs₀).Shift ((Y ε u).reindex hs₀) d := by
  have hX := ha.sampled_seed hg hs hp hi hb hv h₂ hd
  filter_upwards [TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),
    ha.switched_near hg hs hp hi hb hv hM hA h₂ (by linarith : p+3 ≤ (d:ℝ)) hf] with ε he hc u s hm hu
  refine (hX.reindex hm).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl) ?_ ?_
  · filter_upwards [hm.eventually (ha.joined_axis hg hs hp hi hb hM hA h₂ hd he)] with x hx j _
    change bg j ∘ J ε u x ∘ ofReal =ᶠ[𝓝 ((z x).re)] bg j ∘ T x ∘ ofReal
    rw [atHeight,point_re]
    exact (hx u).2.fun_comp (bg j)
  refine IsBigO.of_bound ‖lift w‖ ?_
  filter_upwards [hm.eventually hc,hu] with x hx hu
  change ‖(φ x (z x) + W ε u x (z x) • lift w) - (φ x (z x) + H x (z x) • lift w)‖ ≤ ‖lift w‖ * ‖|(z x).im|^(d+3)‖
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_of_nonneg (by positivity),show (z x).im = v x from point_im _ _,mul_comm]
  exact mul_le_mul_of_nonneg_left (hx u hu) (norm_nonneg _)

end Hilbert16.Flags.Layout.ArcCenters

