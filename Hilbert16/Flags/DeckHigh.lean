module

public import Hilbert16.Flags.DeckBelt
public import Hilbert16.Flags.MasterDecay

@[expose] public section

/-! Each component of the master has arbitrarily strong
exponential damping in the logarithmic size of a protected level. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))
variable (j : ι)
local notation "g" => component D.seed j
local notation "W" => (fun t => component (D.row t) j)
local notation "G" => (fun x : β × ℂ => W i (Prod.fst x) - g (Prod.fst x))
local notation "E" => D.echo bg B
local notation "sub" => (fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id (e δ) Ω))

variable (hj : i ≠ 0)
local notation "𝒪" => (D.overlap bg B i A p)
local notation "τ" => (fun i => W i ∘ Prod.fst)
local notation "Q" => TargetFamily.depthCost X i

local notation "r" => (radius k (β:=β))
local notation "ℬ" => TargetFamily.belt X i
local notation "C₀" => (fun ε x => mixture (D.gates bg ε (Prod.fst x) i) (τ i x) (τ (prev i) x))
variable (hd' : p+5 ≤ (d:ℝ))
include hg hs h h' u' hM hA hp hk hj hd'

local notation "V" => (fun ε => component (D.shift bg ε 0) j ∘ Prod.fst)
local notation "J" => (fun ε x => defectSize 1 (V ε x) (z x))
include u

theorem Draft.high_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in Ω,
    Highest (D.gates bg ε x.1) (z x) i → J ε x ≤ Real.exp (-t*Q x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  filter_upwards [h.belt_decay hg hs u h' u' hM hA hp hk j hj hd',
    ArcCenters.taper_width.eventually (u.echo_depth hg hs h hM hA hp hd (i:=i)),
    ArcCenters.taper_width.eventually (u.echo_damping hg hs h hM hA hp hd j (i:=i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he hd hu
  obtain ⟨t,ht,hh⟩ := hh
  have hp' : 0 < ε/4 := div_pos hu.1 (by norm_num)
  have hc : 0 < (ε/4)/4 := by positivity
  refine ⟨t,ht,?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp hu,
    eventually_inf_principal.mp hh,eventually_inf_principal.mp (he (ε/4) hp'),
    eventually_inf_principal.mp (hd.2 (t/((ε/4)/4)) (by positivity))] with x hx hh he hd h
  let s := fun i₁ => τ i₁ x
  by_cases hχ : D.gates bg ε x.1 i =ᶠ[𝓝 (z x)] 1
  · have hm : V ε x =ᶠ[𝓝 (z x)] τ i x := h.inner s (g x.1) 0 (Nat.zero_le _) hχ
    have hZ := hx.highest h
    have hb := (he hZ.2).2.2 hZ.1.2
    change defectSize 1 (V ε x) _ ≤ _
    rw [defectSize_congr hm]
    refine ((less_defect _ _).trans (hd hZ.2)).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hb (div_pos ht hc).le
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
    linarith
  have hm : V ε x =ᶠ[𝓝 (z x)] mixture (D.gates bg ε x.1 i) (s i) (s (prev i)) := by
    have hm := hx.mixture_at s (g x.1) h (Nat.zero_le _)
    rwa [lowerField,ite_eq_right hj] at hm
  exact (defectSize_congr hm _).trans_le (hh ⟨h,hχ⟩)

theorem Draft.master_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in Ω,
    z x ∈ L.targetZone (a x) (b x) A B p i → J ε x ≤ Real.exp (-C*(X).rayValue i x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := h.sampling.attains hg hs
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ i₁,i ≤ i₁ → ∃ t>0,∀ᶠ x in Ω,Highest (D.gates bg ε x.1) (z x) i₁ → J ε x ≤ Real.exp (-t*(X).depthCost i₁ x) := by
    refine eventually_all.mpr fun i₁ => ?_
    by_cases h'₀ : i ≤ i₁
    · have hu := ((Fin.pos_iff_ne_zero.mpr hj).trans_le h'₀).ne'
      exact (h.high_decay hg hs u h' u' hM hA hp hk j hu hd').mono fun _ h _ => h
    exact .of_forall fun _ h' => (h'₀ h').elim
  filter_upwards [hh,ArcCenters.taper_width.eventually (u.child_depth hg hs h hM hA hp hd j hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh hc he C hC
  have ht (i₁ : Fin (n+1)) (hj : i ≤ i₁) (t : ℝ) (ht : 0 < t) :
      ∀ᶠ x in Ω,z x ∈ L.targetActive (a x) (b x) A B p i₁ (5*ε) →
        Real.exp (-t*(X).depthCost i₁ x) ≤ Real.exp (-C*(X).rayValue i x) := by
    have h₀ : Tendsto id ((X).part A p i₁ (5*ε)) Ω := tendsto_id.mono_left TargetFamily.part_le
    have hw := (TargetFamily.part_here («P»:=X) (A:=A) (p:=p) (i:=i₁) (δ:=5*ε)).mono fun _ h => h.1.1.2.1
    exact eventually_inf_principal.mp ((S.reindex h₀).thin_depth hj hw ht hC)
  have hT := h.tapers hg hs u hM hA hp he
  have hu : ∀ᶠ x in Ω,∀ i₁,i ≤ i₁ → Highest (D.gates bg ε x.1) (z x) i₁ → J ε x ≤ Real.exp (-C*(X).rayValue i x) := by
    refine eventually_all.mpr fun i₁ => ?_
    by_cases h'₀ : i ≤ i₁
    · obtain ⟨t,hp,hh⟩ := hh i₁ h'₀
      filter_upwards [hh,ht _ h'₀ _ hp,hT] with x hh ht hT _ h
      exact (hh h).trans (ht (hT.highest h).2)
    exact .of_forall fun _ h' => (h'₀ h').elim
  obtain ⟨t,hp,hc⟩ := hc
  filter_upwards [hT,hu,TargetFamily.of_overlap hc,ht i le_rfl _ hp] with x hT hu hc ht hz
  obtain ⟨h₁,h₂,hm⟩|⟨i₁,hj,hm⟩ := hT.master (fun i₁ => τ i₁ x) (g x.1) hj hz
  · exact (defectSize_congr hm _).trans_le ((less_defect _ _).trans ((hc h₁ h₂).trans (ht h₁)))
  exact hu i₁ hj hm

end Deck
end Hilbert16.Flags.Layout


