module

public import Hilbert16.Flags.EchoDepth
public import Hilbert16.Flags.CostDisc
public import Hilbert16.Flags.LayerThick

@[expose] public section

/-! Difference bounds persist on polynomial discs wherever
the parent scale has a positive cosine margin. -/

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

theorem Data.overlap_disc : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ η : ℝ,0 < η → ∀ N,∃ s > (0:ℝ),∀ᶠ x in 𝒪 δ,
    η ≤ (X).depthTilt i x → ∀ t,dist t (z x) ≤ |v x|^(k+3) →
      DiscEstimate.DiscData N (τ i x - τ (prev i) x) t (2*Real.exp (-s*D x)) := by
  have hr := depth_decay hv (by omega : 0 < k+3)
  let u := depthRadius v (k+3)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  let W₀ := surround m z u
  let G := ha.disc hb v hr
  have hV : Tendsto t W₀ (𝓝 0) := surround.height hr (hv.congr' (.of_forall fun _ => (point_im _ _).symm))
  have hZ := ha.disc_place hb v hr
  obtain ⟨h₁,h₃⟩ := ha.in_disc hb v hr
  let Y := G.scene bg (T ∘ Prod.fst) t
  have hu := h₁.overlap_data hg hs hp hi h₃ hV hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+3 ≤ (d:ℝ)) hf hG hj
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ η hη N
  have hr' : ∀ᶠ x in m,u x ≤ 1*|v x|^(k+3) := .of_forall fun _ => (one_mul _).ge
  let R := surround (𝒪 δ) z u
  have h₀ : R ≤ surround (e δ) z u := surround.mono_base inf_le_left
  have hW : R ≤ W₀ := h₀.trans (surround.mono_base TargetFamily.part_le)
  have hr'' := ha.surround_active hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
      hr' hp.outer.pos h₂ (lt_add_one _) hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have ht : R ≤ Y.overlap A (p+1) i ε :=
    le_inf (h₀.trans (hr'' i)) ((surround.mono_base inf_le_right).trans (hr'' (prev i)))
  have hC := ha.surround_core hg hs hp.outer.profile hi hb hv hr (by omega : 0 < d+2)
    hr' (half_pos hη).le (half_lt_self hη) i
  have hD := ha.cost_disc (d:=d) (k:=k) (A:=A) (p:=p) (i:=i) (δ:=δ) hg hs hp hi hb hv hr (.of_forall fun _ => le_rfl)
  obtain ⟨s,hs,hu⟩ := hu (η/2) (half_pos hη) N
  have hu := hu.filter_mono ht
  rw [hZ] at hu
  refine ⟨s/4,by positivity,?_⟩
  filter_upwards [surround.every.mp hu,surround.every.mp (hC.filter_mono hW),surround.every.mp (hD.filter_mono h₀),
    TargetFamily.part_here.filter_mono (show 𝒪 δ ≤ e δ from inf_le_left)] with x hu hc hd hx hη t ht
  have hcore := hc t ht ⟨hx.1.1,hη⟩
  have hc : η/2 ≤ Y.depthTilt i (x,t) := by
    unfold TargetFamily.depthTilt TargetFamily.speed TargetFamily.path
    rw [show Y.place = Prod.snd from hZ]
    exact hcore.2
  refine (hu t ht hc).weaken (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hdepth := mul_le_mul_of_nonneg_left (hd t ht) hs.le
  change -s*Y.depthCost i (x,t) ≤ -(s/4)*D x
  linarith

end Hilbert16.Flags.Layout.ArcCenters

