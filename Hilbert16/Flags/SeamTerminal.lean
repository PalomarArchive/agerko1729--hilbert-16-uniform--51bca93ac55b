module

public import Hilbert16.Flags.SeamCurve
public import Hilbert16.Flags.AnalyticExpJets
public import Hilbert16.Flags.RecedingJets

@[expose] public section

/-! A terminal analytic germ composed with independent pilot
arcs inherits their finite-order horizontal jet limits. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)

lemma norm_complex {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    ‖iteratedDeriv k g z‖ ≤ ‖iteratedFDeriv ℝ k g z‖ := by
  induction k generalizing g with
  | zero => rw [iteratedDeriv_zero,norm_iteratedFDeriv_zero]
  | succ k ih =>
    let B := ContinuousLinearMap.apply ℝ ℂ (1:ℂ)
    have hB : ‖B‖ ≤ 1 := by
      refine B.opNorm_le_bound zero_le_one fun u => ?_
      simpa [B] using u.le_opNorm (1:ℂ)
    have he : deriv g =ᶠ[𝓝 z] B ∘ fderiv ℝ g := by
      filter_upwards [hg.eventually_analyticAt] with w hw
      rw [comp_apply,hw.differentiableAt.fderiv_restrictScalars ℝ]
      rfl
    rw [iteratedDeriv_succ',← norm_iteratedFDeriv_fderiv]
    refine (ih hg.deriv).trans ?_
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    have hp := B.norm_iteratedFDeriv_comp_left
      ((hg.restrictScalars (𝕜:=ℝ)).fderiv.contDiffAt (n:=k)) le_rfl
    exact hp.trans (mul_le_of_le_one_left (norm_nonneg _) hB)

variable (h : Curves m u φ y N) {F₀ : (ι→ℂ) → ℂ}
include h
lemma Curves.jets : RecedingJets m (lift y) N φ z₀ := by
  refine ⟨h.regular.mono (fun _ hx => hx.1.restrictScalars.contDiffAt),h.limit,fun k hk hN => ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.regular.mono fun _ hx => ExpJets.real_complex hx.1 k)
    (tendsto_zero_iff_norm_tendsto_zero.mp (h.stops k hk hN))

theorem Curves.terminal (hF : AnalyticAt ℂ F₀ (lift y)) :
    QuietThrough m z₀ (fun x => F₀ ∘ φ x) (F₀ (lift y)) N := by
  have ht := h.jets.comp hF.restrictScalars.contDiffAt
  have hd := (h.regular.and (h.limit.eventually hF.eventually_analyticAt)).mono fun _ ha => ha.2.comp ha.1.1
  refine ⟨hd,ht.value,fun k hk hN => tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hd.mono fun _ hv => norm_complex hv k) (ht.jets k hk hN)

end Hilbert16.Flags.RealProfile

