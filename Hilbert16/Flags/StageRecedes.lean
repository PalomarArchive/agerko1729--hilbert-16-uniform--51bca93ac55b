module

public import Hilbert16.Flags.StageCap

@[expose] public section

/-! The blended solutions have the same receding jet behavior
as the analytic branch on the real axis. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
variable {β E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : Filter β} {z : β → ℂ} {u : E} {f g : β → ℂ → E} {N : ℕ}

lemma RecedingJets.congr (h : RecedingJets m u N f z) (he : ∀ᶠ x in m,f x =ᶠ[𝓝 (z x)] g x) :
    RecedingJets m u N g z :=
  ⟨(h.smooth.and he).mono (fun _ hh => hh.1.congr_of_eventuallyEq hh.2.symm),
    h.value.congr' (he.mono fun _ hh => hh.eq_of_nhds),
    fun k hk ht => (h.jets k hk ht).congr' (he.mono fun _ hh => congrArg norm (hh.iteratedFDeriv ℝ k).eq_of_nhds)⟩

lemma RecedingJets.of_cap {A : β → ℝ} (h : Tendsto A m (𝓝 0)) (hg : ∀ᶠ x in m,JetCap N (f x) (z x) (A x)) :
    RecedingJets m 0 N f z := by
  refine ⟨hg.mono (fun _ h => h.smooth),squeeze_zero_norm' ?_ h,
    fun k _ ht => squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hg.mono fun _ h => h.size k ht) h⟩
  filter_upwards [hg] with x hx
  simpa only [norm_iteratedFDeriv_zero] using hx.size 0 (Nat.zero_le _)

lemma RecedingJets.partition {s : Set β}
    (h : RecedingJets (m ⊓ 𝓟 s) u N f z) (hh : RecedingJets (m ⊓ 𝓟 sᶜ) u N f z) :
    RecedingJets m u N f z := by
  have he (t : β → Prop) (h : ∀ᶠ x in m ⊓ 𝓟 s,t x) (g : ∀ᶠ x in m ⊓ 𝓟 sᶜ,t x) : ∀ᶠ x in m,t x := by
    filter_upwards [eventually_inf_principal.mp h,eventually_inf_principal.mp g] with x h g
    exact (em (x ∈ s)).elim h g
  exact ⟨he _ h.smooth hh.smooth,fun _ hs => he _ (h.value hs) (hh.value hs),
    fun k hk ht _ hs => he _ (h.jets k hk ht hs) (hh.jets k hk ht hs)⟩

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


include hg hs hp hi ha hb hv hM hA h₂ hd hf hk
theorem Data.switched_recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N,N+(1+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ (u : ℕ) (s : Filter β),s ≤ m → (∀ᶠ x in s,L.Protected (P.a x) (b x) A B p u (z x)) →
      RecedingJets s 0 N (W ε u) z := by
  have ht := taper_width.eventually (ha.layer_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk (i:=Fin.last n))
  filter_upwards [ht,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5),
    ha.switched_cap hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε ht he hc N hN u s hsm hu
  let r₀ := s ⊓ 𝓟 {x | v x = 0}
  let r₁ := s ⊓ 𝓟 {x | v x ≠ 0}
  have h₀ : r₀ ≤ m := inf_le_left.trans hsm
  have h₁ : r₁ ≤ m := inf_le_left.trans hsm
  have hh := ha.tapers hg hs hp.outer.profile hi hv hb hM hA h₂ (by omega : 0 < d+2) he
  refine RecedingJets.partition (s:={x | v x = 0}) ?_ ?_
  · have he : ∀ᶠ x in r₀,z x ∈ L.targetActive (P.a x) (b x) A B p (Fin.last n) (5*ε) ∧
        W ε u x =ᶠ[𝓝 (z x)] σ (Fin.last n) (d+2) x := by
      refine eventually_inf_principal.mpr ?_
      filter_upwards [hh.filter_mono hsm] with x hh hv
      have hd := hh.axis ((point_im _ _).trans hv) (fun i => σ i (d+2) x) (H x)
      exact ⟨hd.1,hd.2 u⟩
    exact ((ht N (by omega)).mono (le_inf h₀ (le_principal_iff.mpr (he.mono fun _ h => h.1)))).congr
      (he.mono fun _ h => h.2.symm)
  have hV := ((hv.abs.const_mul (1+2^(N+1))).mono_left h₁)
  rw [abs_zero,mul_zero] at hV
  have hD : RecedingJets r₁ 0 N (W ε u-H) z := by
    refine RecedingJets.of_cap hV (eventually_inf_principal.mpr ?_)
    filter_upwards [(hc N 1 hN).filter_mono hsm,hu] with x hx hu hv
    simpa only [Pi.sub_apply,pow_one] using hx u hu hv
  have hs := hD.add ((ha.seed_recedes hg hs hp.outer.profile hi hv N (d+2)).mono h₁)
  rw [zero_add,sub_add_cancel] at hs
  exact hs

theorem Data.joined_recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ N,N+(1+(4*N+1)+1+(k+3)*N) ≤ d+3 →
    ∀ (u : ℕ) (s : Filter β),s ≤ m → (∀ᶠ x in s,L.Protected (P.a x) (b x) A B p u (z x)) →
      RecedingJets s (lift y) N (P.joined bg w φ U (d+2) ε u) z := by
  filter_upwards [ha.switched_recedes hg hs hp hi hb hv hM hA h₂ hd hf hk] with ε hh N hN u s hsm hu
  let J := fun t : ℂ => t • lift w
  have hJ : ContDiffAt ℝ N J 0 := by unfold J;fun_prop
  have hV := ((ha.original_jets hv hb N).mono hsm).add ((hh N hN u s hsm hu).comp hJ)
  rw [show J 0 = 0 by simp [J],add_zero] at hV
  exact hV

end Hilbert16.Flags.Layout.ArcCenters


