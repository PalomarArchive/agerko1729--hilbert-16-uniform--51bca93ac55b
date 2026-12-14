module

public import Hilbert16.Flags.DepthCost
public import Hilbert16.Flags.Zone.ArcDiscs

@[expose] public section

/-! The junction cost on the surrounding disc remains at
least a quarter of its original value. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)

variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {d : ℕ} {K J : Set Y} {Q : L.TargetFamily m B (Y:=Y)}

theorem MotionGap.depth (h : P.MotionGap Q (P.heightPow d)) (S : P.Attains bg K) (T : Q.Attains bg J)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) :
    ∀ᶠ x in m,P.depthCost i x/4 ≤ Q.depthCost i x := by
  have hf := S.forward_bounds hw
  have hd := (hf.constant (δ:=P.speed i * P.heightPow d) i).trans_tendsto (hf.height_loss hw ht d)
  have ha := ((h.path_difference S hw hd le_rfl).trans_tendsto hd).norm
  rw [norm_zero] at ha
  filter_upwards [ha.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
    (h.speed_ratio S T hd).eventually_le_const (by norm_num : (1:ℝ)<2),
    (S.grows i).eventually_gt_atTop 0,(T.grows i).eventually_gt_atTop 0] with x ha hh hs ht
  rw [Pi.sub_apply,norm_sub_rev] at ha
  have hm : ‖(P.point x).1 i‖ ≤ 2*‖(Q.point x).1 i‖ := double_exp_norm ha
  have hu := mul_le_mul hm ((div_le_iff₀ hs).mp hh) ht.le (by positivity)
  rw [depthCost,depthCost,div_div,div_le_div_iff₀ (by positivity) ht]
  linarith

end Hilbert16.Flags.Layout.TargetFamily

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

local notation "e" => TargetFamily.part X A p i
local notation "H" => (fun x => seed (K x) (d+2))
local notation "W" => (P.switched bg w φ U (d+2))
local notation "χ" => P.switches bg w φ U (d+2)
local notation "b" => TargetFamily.background X

include hg hs hp hi ha hb hv
theorem Data.cost_disc {u : β → ℝ} (hr : Tendsto u m (𝓝 0))
    (hR : ∀ᶠ x in m,u x ≤ |v x|^(k+3)) {δ : ℝ} :
    ∀ᶠ x in surround (e δ) z u,(X).depthCost i x.1/4 ≤
      ((ha.disc hb v hr).scene bg (T ∘ Prod.fst) (im ∘ Prod.snd)).depthCost i x := by
  have hd' : 0 < d+2 := by omega
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv hd'
  obtain ⟨Q⟩ := ha.disc_attains hg hs hp.outer.profile hi hb hv hr hd'
  have hD := ha.provision_gap (d:=d+2) (k:=k) (R:=1) hg hs hp.outer.profile hi hb hv hr
    (hR.mono fun _ h => h.trans_eq (one_mul _).symm)
  have h₀ : Tendsto id (surround (e δ) z u) (surround m z u) := tendsto_id.mono_left (surround.mono_base TargetFamily.part_le)
  have h₁ : Tendsto Prod.fst (surround m z u) m := surround.base
  have h₂ : Tendsto Prod.fst (surround (e δ) z u) (e δ) := surround.base
  have hh := h₂.eventually (TargetFamily.part_here (P:=X) (A:=A) (p:=p) (i:=i) (δ:=δ))
  have hs : Tendsto (fun x => ((X).place x).im) m (𝓝 0) := by simpa only [scene,atHeight,point_im] using hv
  exact (hD.reindex h₀).depth ((S.backOne.reindex h₁).reindex h₀) (Q.reindex h₀)
    (i:=i) (hh.mono fun _ h => h.1.1.2.1) ((hs.comp h₁).comp h₀)

end Hilbert16.Flags.Layout.ArcCenters

