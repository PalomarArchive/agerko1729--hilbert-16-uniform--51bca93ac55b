module

public import Hilbert16.Flags.DeckCap
public import Hilbert16.Flags.DeckStage
public import Hilbert16.Flags.DeckDraft

@[expose] public section

/-! The blended vector is smooth and its first two derivatives
tend to zero throughout each protected stage. -/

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

variable (ht : SeamJets m B y (D.row (Fin.last n)))
local notation "V" => (fun v t => component (D.shift bg v t) j ∘ Prod.fst)
local notation "S" => (fun x : β × ℂ => (re (Prod.snd x):ℂ))

omit [l.NeBot] in
include ht in
lemma SeamJets.top_recedes : RecedingJets Ω (lift y j) 2 (W (Fin.last n) ∘ Prod.fst) S := by
  have ht' : ∀ᶠ x in Ω,AnalyticAt ℂ (W (Fin.last n) x.1) (x.2.re:ℂ) :=
    ht.regular.mono fun _ hh => ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp hh.1
  refine ⟨ht'.mono fun _ hh => hh.restrictScalars.contDiffAt,tendsto_pi_nhds.mp ht.limit j,fun q hq _ => ?_⟩
  have hv := (tendsto_pi_nhds.mp (ht.jets q hq) j).norm
  simp only [Pi.zero_apply,norm_zero] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [ht.regular,ht'] with x hx hh
  rw [← coordinate_jet hx.1]
  exact ExpJets.real_complex hh q

omit [l.NeBot] in
include h in
lemma Draft.seed_recedes : RecedingJets Ω (lift y j) 2 (g ∘ Prod.fst) Prod.snd := by
  have ht := h.jets.comp (ContinuousLinearMap.proj j : (ι→ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  exact ⟨ht.smooth.mono fun _ hx => hx.of_le (by norm_num),ht.value,fun k hk hh => ht.jets k hk (by omega)⟩

include hg hs h u h' u' hM hA hp hk ht
variable (hd' : p+5 ≤ (d:ℝ)) (hsize : 13+(k+3)*2 < d)
include hd' hsize

lemma Draft.recedes_channel : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ Ω →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y j) 2 (V ε t) Prod.snd := by
  filter_upwards [h.blend_cap hg hs u h' u' hM hA hp hk j hd',TestPath.small_parameters (by norm_num : (0:ℝ)<1/5)]
    with ε hc he t s hm hu
  let r₀ := s ⊓ 𝓟 {x | x.2.im = 0}
  let r₁ := s ⊓ 𝓟 {x | x.2.im ≠ 0}
  have h₀ : r₀ ≤ Ω := inf_le_left.trans hm
  have h₁ : r₁ ≤ Ω := inf_le_left.trans hm
  refine RecedingJets.partition (s:={x | x.2.im=0}) ?_ ?_
  · have he' : ∀ᶠ x in r₀,x.2 = (x.2.re:ℂ) := eventually_inf_principal.mpr (.of_forall fun x hx => (recover hx).symm)
    have hj := (ht.top_recedes j).mono h₀
    have hj' : RecedingJets r₀ (lift y j) 2 (W (Fin.last n) ∘ Prod.fst) Prod.snd := by
      refine ⟨(hj.smooth.and he').mono fun _ hx => hx.2.symm ▸ hx.1,hj.value.congr' ?_,fun q hq hq' => (hj.jets q hq hq').congr' ?_⟩
      · exact he'.mono fun _ hx => congrArg _ hx.symm
      exact he'.mono fun x hx => congrArg (fun v => ‖iteratedFDeriv ℝ q (W (Fin.last n) x.1) v‖) hx.symm
    refine hj'.congr ?_
    filter_upwards [(h.axis hg hs u hM hA hp he).filter_mono h₀,he'] with x hx hv
    rw [hv]
    exact ((hx t).1.symm.fun_comp (fun v => v j))
  have hv := ((late.height (B:=B) (m:=m)).abs.const_mul (1+2^3)).mono_left h₁
  rw [abs_zero,mul_zero] at hv
  have hD : RecedingJets r₁ 0 2 (V ε t - g ∘ Prod.fst) Prod.snd := by
    refine RecedingJets.of_cap hv (eventually_inf_principal.mpr ?_)
    filter_upwards [(hc 1 (by omega)).filter_mono hm,hu] with x hx hu hv
    simpa only [Pi.sub_apply,pow_one,comp_apply] using hx t hu hv
  have hh := hD.add ((h.seed_recedes j).mono h₁)
  rw [zero_add,sub_add_cancel] at hh
  exact hh

theorem Draft.recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ Ω →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y) 2 (D.shift bg ε t ∘ Prod.fst) Prod.snd := by
  filter_upwards [eventually_all.mpr fun j => h.recedes_channel hg hs u h' u' hM hA hp hk j ht hd' hsize]
    with ε hh t s hm hu
  exact RecedingJets.pi fun j => hh j t s hm hu

end Deck
end Hilbert16.Flags.Layout


