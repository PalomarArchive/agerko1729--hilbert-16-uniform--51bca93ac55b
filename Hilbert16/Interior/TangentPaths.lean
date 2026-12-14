module

public import Hilbert16.Interior.TangentDirections
public import Hilbert16.Interior.ProbeRays

@[expose] public section

/-! # Tangent paths on regular parameter fibres -/

noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.TangentDirections

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

abbrev Index (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := Fin (finrank ℝ X)

def dir (F : P × X → Y) (B : Y →L[ℝ] X) (i : Index X) (z : P × X) : P × X :=
  (0,tangent (jac F z) B (finBasis ℝ X i))

def minor (F : P × X → Y) (B : Y →L[ℝ] X) (z : P × X) :=
  determinant ((jac F z).comp B)

variable {F : P × X → Y} {B : Y →L[ℝ] X} {z : P × X} {p : P} {x : X}

theorem analytic_dir (h : AnalyticAt ℝ F z) (i : Index X) : AnalyticAt ℝ (dir F B i) z :=
  analyticAt_const.prod (analytic_tangent (analytic_jac h) B _)

omit [FiniteDimensional ℝ X] in
theorem analytic_minor (h : AnalyticAt ℝ F z) : AnalyticAt ℝ (minor F B) z :=
  (analytic_determinant _).comp (analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y)
    (analytic_jac h) analyticAt_const)

theorem lifted_path (hF : AnalyticAt ℝ F (p,x)) (hd : minor F B (p,x) ≠ 0)
    {γ : ℝ → X} (ha : AnalyticAt ℝ γ 0) (hx : γ 0 = x) (hz : ∀ᶠ t in 𝓝 0, F (p,γ t) = F (p,x)) :
    ∃ c : ℝ → Index X → ℝ, ContinuousAt c 0 ∧ ∀ᶠ t in 𝓝 0,
      HasDerivAt (fun s => (p,γ s)) (∑ i, c t i • dir F B i (p,γ t)) t := by
  let g := fun t => (p,γ t)
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.prod ha
  have hg₀ : g 0 = (p,x) := by simp [g,hx]
  have hgt : Tendsto g (𝓝 0) (𝓝 (p,x)) := hg₀ ▸ hg.continuousAt.tendsto
  let c := fun t i => (finBasis ℝ X).repr (deriv γ t) i / minor F B (g t)
  have hm : AnalyticAt ℝ (minor F B) (p,x) := analytic_minor hF
  have hc : ContinuousAt c 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    let b := LinearMap.toContinuousLinearMap ((finBasis ℝ X).coord i)
    exact (b.continuous.continuousAt.comp ha.deriv.continuousAt).div
      (hm.continuousAt.comp_of_eq hg.continuousAt hg₀) (hg₀.symm ▸ hd)
  refine ⟨c,hc,?_⟩
  filter_upwards [ha.eventually_analyticAt,hgt.eventually hF.eventually_analyticAt,
    hgt.eventually (hm.continuousAt.eventually_ne hd),eventually_eventually_nhds.mpr hz] with t ha hf hd he
  have hv := (hasDerivAt_const t p).prodMk ha.differentiableAt.hasDerivAt
  have h₀ : jac F (p,γ t) (deriv γ t) = 0 :=
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hv).unique
      ((hasDerivAt_const t (F (p,x))).congr_of_eventuallyEq he)
  refine hv.congr_deriv ?_
  have hi := congrArg (ContinuousLinearMap.inr ℝ P X) (expansion h₀ hd)
  simp only [map_sum,map_smul] at hi
  exact hi

theorem vanishing {f : P × X → ℝ} (hF : AnalyticAt ℝ F (p,x)) (hf : AnalyticAt ℝ f (p,x))
    (hd : minor F B (p,x) ≠ 0) {S : Finset (List (Index X))}
    (hs : Probe.Closed (dir F B) f S (p,x)) (hz : ∀ w ∈ S, Probe.test (dir F B) f w (p,x) = 0) :
    ∀ᶠ y in 𝓝 x, F (p,y) = F (p,x) → f (p,y) = 0 := by
  have hi : Surjective (fderiv ℝ (fun y => F (p,y)) x) := by
    rw [← jac_eq hF]
    intro y
    obtain ⟨w,hw⟩ := ((determinant_ne_zero _).mp hd).2 y
    exact ⟨B w,hw⟩
  exact Probe.fiber_paths (hF.comp (analyticAt_const.prod analyticAt_id)) hi
    (hf.comp (analyticAt_const.prod analyticAt_id)) fun γ ha hx he => by
    obtain ⟨c,hc,hd⟩ := lifted_path hF hd ha hx he
    exact hs.path (analytic_dir hF) hf hz hc (congrArg (Prod.mk p) hx) hd

end Hilbert16.TangentDirections
