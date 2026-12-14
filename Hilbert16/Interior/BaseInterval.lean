module

public import Hilbert16.Interior.BaseFinite

@[expose] public section

/-!
# Scalar argument boxes cut out intervals

On each side of the clock center every complex argument
moves monotonically on a straight real ray. Hence a whole
box costs at most two endpoints on each side.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Base

def side (e : Bool) (r x : ℝ) := if e then x-r else r-x

theorem side_abs {e r x} (h : 0 < side e r x) : side e r x = |x-r| := by
  cases e
  · change 0 < r-x at h
    simp [side,abs_of_neg (show x-r < 0 by linarith)]
  change 0 < x-r at h
  simp [side,abs_of_pos h]

theorem side_analytic (e r x) : AnalyticAt ℝ (side e r) x := by
  cases e
  · exact analyticAt_const.sub analyticAt_id
  exact analyticAt_id.sub analyticAt_const

theorem side_exists {r x : ℝ} (h : x ≠ r) : ∃ e, 0 < side e r x := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,sub_pos.mpr h⟩
  exact ⟨true,sub_pos.mpr h⟩

variable {α ι : Type} [Fintype ι] {ε : ℝ}

theorem Term.at_pos (t : Term α) (p : α) (r : ℝ) {τ : ℝ} (h : 0 < τ) :
    AnalyticAt ℝ (t.eval p r) τ :=
  analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (Euler.analytic_power _ h))

theorem Term.between (t : Term α) (p : α) (r : ℝ) {w : ℂ} {δ a b c : ℝ}
    (ha : 0 < a) (hb : b ∈ Icc a c)
    (h₁ : dist (t.eval p r a) w < δ) (h₂ : dist (t.eval p r c) w < δ) :
    dist (t.eval p r b) w < δ := by
  let L : ℝ →ₗ[ℝ] ℂ := LinearMap.id.smulRight (t.coefficient p r)
  have hu (x) : L (x^(t.weight:ℝ)) = t.eval p r x := by simp [L,Term.eval,Complex.real_smul,mul_comm]
  let s := L ⁻¹' ball w δ
  have hs : s.OrdConnected := ((convex_ball w δ).linear_preimage L).ordConnected
  have hh (x) : x^(t.weight:ℝ) ∈ s ↔ dist (t.eval p r x) w < δ := by
    simp only [s,mem_preimage,mem_ball,hu]
  apply (hh _).mp
  rcases le_total 0 (t.weight:ℝ) with h|h
  · exact hs.out ((hh _).mpr h₁) ((hh _).mpr h₂)
      ⟨Real.rpow_le_rpow ha.le hb.1 h,Real.rpow_le_rpow (ha.trans_le hb.1).le hb.2 h⟩
  exact hs.out ((hh _).mpr h₂) ((hh _).mpr h₁)
    ⟨Real.rpow_le_rpow_of_nonpos (ha.trans_le hb.1) hb.2 h,Real.rpow_le_rpow_of_nonpos ha hb.1 h⟩

namespace Chart

variable (A : Chart α ι ε) (p : α) (r : ℝ)

def domain := {τ : ℝ | 0 < τ ∧ A.args p r τ ∈ ball A.center (A.radius/2)}

theorem connected_domain : (A.domain p r).OrdConnected := by
  refine ⟨fun a ha c hc b hb => ⟨ha.1.trans_le hb.1,?_⟩⟩
  let h := half_pos A.pos
  exact (dist_pi_lt_iff h).mpr fun i => (A.input i).between p r ha.1 hb
    ((dist_pi_lt_iff h).mp ha.2 i) ((dist_pi_lt_iff h).mp hc.2 i)

def base (e : Bool) := side e r ⁻¹' A.domain p r

theorem connected_base (e : Bool) : (A.base p r e).OrdConnected := by
  refine ⟨fun a ha c hc b hb => ?_⟩
  cases e
  · exact (A.connected_domain p r).out hc ha ⟨sub_le_sub_left hb.2 r,sub_le_sub_left hb.1 r⟩
  exact (A.connected_domain p r).out ha hc ⟨sub_le_sub_right hb.1 r,sub_le_sub_right hb.2 r⟩

def formula (τ : ℝ) (i : ι) := (A.lead i).eval p r τ * A.shape (A.args p r τ) i

theorem analytic_formula : AnalyticOnNhd ℝ (A.formula p r) (A.domain p r) := by
  intro τ h
  have hu : AnalyticAt ℝ (A.args p r) τ := AnalyticAt.pi fun i => (A.input i).at_pos p r h.1
  have hr := (A.analytic _ (ball_subset_closedBall (ball_subset_ball (half_le_self A.pos.le) h.2))).comp hu
  exact AnalyticAt.pi fun i => ((A.lead i).at_pos p r h.1).mul
    (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).comp hr)

def branch (e : Bool) (x : ℝ) := A.formula p r (side e r x)

theorem analytic_branch (e : Bool) : AnalyticOnNhd ℝ (A.branch p r e) (A.base p r e) :=
  fun x hx => (A.analytic_formula p r _ hx).comp (side_analytic e r x)

theorem branch_zero (he : ε ≤ 1) (e : Bool) {x : ℝ} (hx : x ∈ A.base p r e) (i : ι) :
    A.branch p r e x i = 0 ↔ (A.lead i).coefficient p r = 0 := by
  have hu := A.margin _ (ball_subset_closedBall (ball_subset_ball (half_le_self A.pos.le) hx.2)) i
  have hp : A.shape (A.args p r (side e r x)) i ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hu
    exact hu.not_ge he
  have hh := (Real.rpow_pos_of_pos hx.1 ((A.lead i).weight:ℝ)).ne'
  simp [branch,formula,Term.eval,hp,hh]

end Chart
end Hilbert16.Interior.Base

