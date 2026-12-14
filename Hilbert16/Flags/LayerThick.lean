module

public import Hilbert16.Flags.LayerData
public import Hilbert16.Flags.DiscRates
public import Hilbert16.Flags.Zone.ArcDiscs

@[expose] public section

/-! A polynomial thickness reserve turns the
value control of a solved row into real jet control. -/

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
local notation "b" => a i (d+2)
include hg hs hp hi ha hb hv hM hA h₂ hd hf hk

theorem Data.thick_jets : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+(q+(k+3)*N) ≤ d+3 →
    ∃ C ≥ (0:ℝ),∀ᶠ x in e δ,v x ≠ 0 → ‖iteratedFDeriv ℝ N (b x) (z x)‖ ≤ C*|v x|^q := by
  have hr := depth_decay hv (by omega : 0 < k+3)
  let u := depthRadius v (k+3)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  let W := surround m z u
  let G := ha.disc hb v hr
  have hV : Tendsto t W (𝓝 0) := surround.height hr (hv.congr' (.of_forall fun _ => (point_im _ _).symm))
  have hZ := ha.disc_place hb v hr
  obtain ⟨h₁,h₃⟩ := ha.in_disc hb v hr
  let Y := G.scene bg (T ∘ Prod.fst) t
  have hu := h₁.layer_data hg hs hp hi h₃ hV hM hA (by linarith : 2 ≤ p+1)
    (by linarith : p+1+3 ≤ (d:ℝ)) hf (i:=i)
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  have hsmall := hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)
  have hw : ∀ᶠ x in m,u x ≤ |(z x).im| := by
    filter_upwards [hsmall] with x hx
    rw [atHeight,point_im]
    exact (pow_le_pow_of_le_one (abs_nonneg _) hx (by omega : 1 ≤ k+3)).trans_eq (pow_one _)
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ N q hq
  have hW : surround (e δ) z u ≤ W := surround.mono_base TargetFamily.part_le
  have ht : surround (e δ) z u ≤ Y.part A (p+1) i ε := 
    ha.surround_active (R:=1) hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
      (.of_forall fun _ => (one_mul _).ge)
      hp.outer.pos h₂ (lt_add_one _) hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1)) i
  obtain ⟨C,hC,hh⟩ := DiscEstimate.derivative_rate N (k+3) q
  refine ⟨C,hC,?_⟩
  have hD := (hu N (q+(k+3)*N) hq).filter_mono ht
  rw [hZ] at hD
  filter_upwards [surround.every.mp hD,surround.every.mp ((surround.double hw).filter_mono hW),
    hsmall.filter_mono TargetFamily.part_le] with x hx he hs hv
  refine hh ⟨abs_pos.mpr hv,hs⟩ fun w hw => (hx w hw).weaken ?_
  have hh := he w hw
  rw [atHeight,point_im] at hh
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) (by norm_num)

end Hilbert16.Flags.Layout.ArcCenters


