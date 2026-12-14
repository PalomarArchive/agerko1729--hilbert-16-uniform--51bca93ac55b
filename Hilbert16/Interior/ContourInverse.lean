module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Hilbert16.Interior.ContourNode

@[expose] public section

/-! # Joint analyticity of the additive inverse and exact clock derivatives -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {q δ z : X → ℂ} {x : X} (hq : AnalyticAt ℂ q x) (hδ : AnalyticAt ℂ δ x) (hz : AnalyticAt ℂ z x)
    (h : Node (q x) (δ x) (z x))
include hq hz h

theorem analytic_diff : AnalyticAt ℂ (fun y => diff (q y) (z y)) x :=
  ((analyticAt_clog h.inside).comp hz).sub ((analyticAt_clog h.inner).comp hq)

include hδ
theorem analytic_input : AnalyticAt ℂ (fun y => input (q y) (δ y) (z y)) x := by
  have hv := (hδ.mul hq).div hz h.z_ne
  exact hv.prod (hv.mul (analytic_diff hq hz h))

theorem analytic_offset : AnalyticAt ℂ (fun y => offset (q y) (δ y) (z y)) x :=
  (principal.hol _ h.valid).comp_of_eq (analytic_input hq hδ hz h) rfl

theorem analytic_loc : AnalyticAt ℂ (fun y => loc (q y) (δ y) (z y)) x :=
  hz.mul (analytic_offset hq hδ hz h).cexp

theorem analytic_turn : AnalyticAt ℂ (fun y => turn (q y) (δ y) (z y)) x :=
  (analytic_diff hq hz h).add (analytic_offset hq hδ hz h)

theorem analytic_denom : AnalyticAt ℂ (fun y => denom (q y) (δ y) (z y)) x :=
  (analytic_loc hq hδ hz h).add (hδ.mul hq)

end
namespace Node
variable {q δ z : ℂ} (h : Node q δ z)
include h

theorem position : loc q δ z = q*Complex.exp (turn q δ z) := by
  rw [loc,turn,diff,Complex.exp_add,Complex.exp_sub,Complex.exp_log h.z_ne,Complex.exp_log h.q_ne]
  field_simp [h.q_ne]

theorem nearby (hs : ‖q‖ < 10*‖z‖) : ∀ᶠ y in 𝓝 z, Node q δ y := by
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem h.inside,
    continuousAt_const.eventually_lt (continuousAt_const.mul continuous_norm.continuousAt) hs] with t ht hs
  exact ⟨h.inner,ht,hs.le,h.small⟩

theorem derivatives (hs : ‖q‖ < 10*‖z‖) : HasDerivAt (turn q δ) (denom q δ z)⁻¹ z ∧
    HasDerivAt (loc q δ) (loc q δ z / denom q δ z) z := by
  have hv := h.nearby hs
  have ha : AnalyticAt ℂ (turn q δ) z := analytic_turn analyticAt_const analyticAt_const analyticAt_id h
  let d := deriv (turn q δ) z
  have ht : HasDerivAt (turn q δ) d z := ha.differentiableAt.hasDerivAt
  have hk : HasDerivAt (loc q δ) (loc q δ z*d) z := by
    rw [h.position,mul_assoc]
    exact (ht.cexp.const_mul q).congr_of_eventuallyEq (hv.mono fun _ h => h.position)
  have he := (hk.add (ht.const_mul (δ*q))).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 z] fun y => loc q δ y + δ*q*turn q δ y from hv.mono fun _ h => h.eqn.symm)
  have hd : d = (denom q δ z)⁻¹ := by
    rw [← one_div,eq_div_iff h.nonzero,denom]
    linear_combination he.unique (hasDerivAt_id z)
  rw [hd] at ht hk
  exact ⟨ht,by rwa [div_eq_mul_inv]⟩

end Node
end Hilbert16.Interior.Contour
