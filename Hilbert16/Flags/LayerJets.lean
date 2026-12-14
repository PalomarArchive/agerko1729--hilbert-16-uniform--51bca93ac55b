module

public import Hilbert16.Flags.LayerExposure
public import Hilbert16.Flags.SeedSize

@[expose] public section

/-! Implicit solutions of intermediate equations
along a Taylor approximation to the real branch. -/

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


lemma layer_ds (x : β) (u t : ℂ)
    (h : DifferentiableAt ℝ (U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x))
      (u,seed (P.equation bg w U.root φ x) d u+t)) :
    ds (U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x)) (u,seed (P.equation bg w U.root φ x) d u+t) =
      fderiv ℝ (L.trialField bg (lift w) (U.centerRow i) (P.input bg (P.provision bg w U.root φ d) x u)) t := by
  let b := seed (P.equation bg w U.root φ x) d u
  let G := U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x)
  have hh : HasFDerivAt (fun s : ℂ => (u,b+s)) (ContinuousLinearMap.inr ℝ ℂ ℂ) t :=
    (hasFDerivAt_const u t).prodMk ((hasFDerivAt_id t).const_add b)
  have ht : HasFDerivAt (fun s : ℂ => G (u,b+s)) (ds G (u,b+t)) t := h.hasFDerivAt.comp t hh
  have he : L.trialField bg (lift w) (U.centerRow i) (P.input bg (P.provision bg w U.root φ d) x u) =
      fun s => G (u,b+s) := by
    funext s;rw [trialField,P.layer_trial];rfl
  rw [he,ht.fderiv]

variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "s" => P.adjustment bg w φ U i (d+2)
local notation "a" => P.input bg T
local notation "r" => TargetFamily.discSize X (d+3)
local notation "σ" => P.layerShift bg w φ U i (d+2)
local notation "b" => (fun x => σ x (z x))
local notation "K" => (fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))
local notation "Z" => (fun x => K x (z x,b x))
local notation "e" => TargetFamily.part X A p i
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf

local notation "W" => overhead i Z z

theorem Data.layer_jets : ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto b (e δ) (𝓝 0) ∧ ∀ N : ℕ,
    ExpJets (e δ) W (N+1) σ z ∧
      ∃ k > 0,∀ᶠ x in e δ,L.JetDamped i (Z x) k
        (∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j (CauchyGreen.dbar (σ x)) (z x)‖) := by
  obtain ⟨g,hh⟩ := ha.branch hg hs hp.outer.profile hi
  have ht := ha.seed_limit hg hs hp.outer.profile hi hv (d+2)
  have hr : Tendsto r m (𝓝 0) := by
    have he := hv.abs.pow (d+3)
    rw [abs_zero,zero_pow (by omega : d+3 ≠ 0)] at he
    exact he.congr' (.of_forall fun x => by simp [TargetFamily.discSize,scene,atHeight])
  filter_upwards [ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd hj hf,
    ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf,
    ha.layer_smooth hg hs hp hi hb hv hM hA h₂ hd hj hf] with δ he hD hR
  have h₀ : e δ ≤ m := TargetFamily.part_le
  have ht' : Tendsto b (e δ) (𝓝 0) := by
    have hu := (ht.mono_left h₀).add (squeeze_zero_norm' ((hD.2 0).mono fun _ h => h.inside.le) (hr.mono_left h₀))
    rw [add_zero] at hu;exact hu
  refine ⟨ht',fun N => ?_⟩
  have H := he.1 (N+1)
  obtain ⟨H₁,H₂⟩ := H.joint hg ht' ((hb.regular hv).filter_mono h₀) (hb.expjets hv h₀ H.site.late _)
  have H₃ : ∀ᶠ x in e δ,∀ᶠ t in 𝓝 (z x,b x),L.Balanced bg (K x t) :=
    .of_forall fun _ => .of_forall fun _ => L.joint_balanced bg _ _
  have H₄ := (H.site.chart (x:=fun x => (z x,b x)) H₃ H₁ H₂).1
  have H₅ : ∀ᶠ x in e δ,ContDiffAt ℝ (N+1:ℕ) (σ x) (z x) ∧
      ∀ᶠ t in 𝓝 (z x), U.centerRow i (K x (t,σ x t)) = 0 := by
    filter_upwards [hR (N+1) (by omega),(Corrects.agrees hg hs hp.outer.profile ha hh).filter_mono h₀]
      with x hx hh
    refine ⟨(hh.smooth_seed (point_re _ _) (d+2) _).add hx.1,?_⟩
    filter_upwards [hx.2.2] with t ht
    rw [input,P.layer_eq] at ht
    exact ht
  have hunit : IsUnit (DiscEstimate.gradient (c:ℂ)) := by
    have hc : (c:ℂ) ≠ 0 := hp.outer.profile.unit
    refine ⟨⟨_,DiscEstimate.gradient (c:ℂ)⁻¹,?_,?_⟩,rfl⟩
    · ext t;change (c:ℂ)*((c:ℂ)⁻¹*t) = t;rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    ext t;change (c:ℂ)⁻¹*((c:ℂ)*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have H₆ : Tendsto (fun x => ds (U.centerRow i ∘ K x) (z x,b x)) (e δ) (𝓝 (DiscEstimate.gradient c)) :=
    he.2.congr' (H₄.regular.mono fun x h => (P.layer_ds bg w φ U i (d+2) x (z x) (s x (z x)) (h.differentiableAt (by simp))).symm)
  have H₇ := H.site.implicit («s»:=σ) H₃ H₁ H₂ (H₅.mono fun _ h => h.2) (H₅.mono fun _ h => h.1)
    (ExpBound.bounded H.site.late (ht'.norm.eventually_le_const (lt_add_one _))) ⟨hunit.unit,H₆⟩
  exact ⟨H₇.1,H₇.2.2⟩

end Hilbert16.Flags.Layout.ArcCenters


