module

public import Hilbert16.Flags.IndexedEquation
public import Hilbert16.Implicit.Tube

@[expose] public section

/-! Solving a holomorphic equation at one frozen point using
the invertible real state Jacobian. No uniform radius is required. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open scoped ContDiff
variable [CompleteSpace Y] {K : X × Y → Y} {s : X → Y} {p : X}

theorem regular_near (hk : ContDiffAt ℝ 1 K (p,s p)) (hs : ContDiffAt ℝ 1 s p)
    (hz : ∀ᶠ z in 𝓝 p,K (z,s z) = 0) (he : IsUnit (ds K (p,s p))) :
    ∀ᶠ z in 𝓝 p,RegularAt K s z := by
  have hh : ContinuousAt (Implicit.graph s) p := continuousAt_id.prodMk hs.continuousAt
  have hd : ContinuousAt (ds K) (p,s p) := (hk.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  filter_upwards [hs.eventually (by simp),hh.eventually (hk.eventually (by simp)),
    hh.eventually (hd.eventually (Units.isOpen.eventually_mem he)),eventually_eventually_nhds.mpr hz] with z hs hk hd hz
  exact ⟨hz,hs.differentiableAt one_ne_zero,hk.differentiableAt one_ne_zero,hd⟩

variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace X] {b : Y}

theorem holomorphic_root (hK : AnalyticAt ℂ K (p,b)) (h₀ : K (p,b) = 0) (h : IsUnit (ds K (p,b))) :
    ∃ g : X → Y,g p = b ∧ AnalyticAt ℂ g p ∧ (∀ᶠ z in 𝓝 p,RegularAt K g z) := by
  let T := (fderiv ℂ K (p,b)).comp (ContinuousLinearMap.inr ℂ X Y)
  have hr : T.restrictScalars ℝ = ds K (p,b) := by
    rw [ds,(hK.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have hi : T.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_isHomeomorph
    change IsHomeomorph (T.restrictScalars ℝ : Y → Y)
    obtain ⟨v,hv⟩ := h
    rw [hr,← hv]
    exact (ContinuousLinearEquiv.ofUnit v).toHomeomorph.isHomeomorph
  have hc : ContDiffAt ℂ ω K (p,b) := hK.contDiffAt
  have hn : ω ≠ 0 := by simp
  let g := hc.implicitFunction hn hi
  have h₁ : g p = b := hc.implicitFunction_apply_self hn hi
  have h₂ : AnalyticAt ℂ g p := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  have h₃ : ∀ᶠ z in 𝓝 p,K (z,g z) = 0 := by
    simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  exact ⟨g,h₁,h₂,regular_near (h₁.symm ▸ (hK.restrictScalars (𝕜 := ℝ)).contDiffAt)
    (h₂.restrictScalars (𝕜 := ℝ)).contDiffAt h₃ (h₁.symm ▸ h)⟩


end Hilbert16.Flags.Response
