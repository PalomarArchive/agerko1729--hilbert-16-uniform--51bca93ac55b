module

public import Hilbert16.Elimination.SmallDerivative

@[expose] public section

/-!
# Identifying the ordinary derivative limits (§8.67)

A leading-term dichotomy for each unnormalized derivative of
the residual suffices. The real mean value theorem identifies
the derivatives of the limiting ordinary equation.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {b : E}

theorem axial_analytic (hf : AnalyticAt ℝ f b) (k : ℕ) (v : E) :
    AnalyticAt ℝ (axial f k v) b := by
  let K := fun q : E × ℝ => f (q.1 + q.2 • v)
  have h : AnalyticAt ℝ K (b,0) :=
    hf.comp_of_eq (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (by simp)
  exact (analytic_vertical h k).comp (f := fun x => (x,(0:ℝ))) (analyticAt_id.prod analyticAt_const)

theorem axial_shift (f : E → ℝ) (k : ℕ) (v b : E) :
    (fun t : ℝ => axial f k v (b + t • v)) = iteratedDeriv k (fun z => f (b + z • v)) := by
  funext t
  unfold axial
  simp_rw [add_assoc,← add_smul]
  rw [iteratedDeriv_comp_const_add (f := fun z : ℝ => f (b + z • v))]
  simp

theorem axial_deriv (hf : AnalyticAt ℝ f b) (k : ℕ) (v : E) :
    HasDerivAt (fun t : ℝ => axial f k v (b + t • v)) (axial f (k+1) v b) 0 := by
  have h : AnalyticAt ℝ (fun z : ℝ => f (b + z • v)) 0 :=
    hf.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
  rw [axial_shift,axial,iteratedDeriv_succ]
  exact (analytic_derivative h k).differentiableAt.hasDerivAt

namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}

def residual (F : B.Scalar) (g : B.Y → ℝ) (k : ℕ) (v : B.Y) (q : B.X × B.Y) :=
  axial (fun y => F (q.1,y)) k v q.2 - axial g k v q.2

@[simp] theorem residual_zero (F : B.Scalar) (g : B.Y → ℝ) (v : B.Y) :
    residual F g 0 v = fun q => F q - g q.2 := by ext q; simp [residual]

theorem residual_along (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (k : ℕ) (v : B.Y) : Along (residual F g k v) (residual F g (k+1) v) v := by
  have h : ∀ᶠ w in B.ranges, AnalyticAt ℝ g w.2 := tendsto_snd.eventually hg.eventually_analyticAt
  filter_upwards [hF,h] with w hw hg
  have hf : AnalyticAt ℝ (fun y => F (w.1,y)) w.2 := hw.comp (analyticAt_const.prod analyticAt_id)
  exact (axial_deriv hf k v).sub (axial_deriv hg k v)

theorem small_jets_of_targets (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)))
    (h : ∀ k v, B.Resolved (residual F g k v)) (v : B.Y) (k : ℕ) : B.Small (residual F g k v) := by
  induction k with
  | zero =>
    apply (h 0 v).small
    rw [residual_zero]
    filter_upwards [ht] with y hy
    simpa only [sub_self] using hy.sub_const (g y)
  | succ k ih => exact (residual_along hF hg k v).small ih (h (k+1) v)

theorem limits_of_targets (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)))
    (h : ∀ k v, B.Resolved (residual F g k v)) : B.Limits F g := by
  refine ⟨hF,hg,fun k v => ?_⟩
  have ha := (small_jets_of_targets hF hg ht h v k).self_of_nhds
  have hb : Tendsto (fun q => axial g k v q.2) B.ranges (𝓝 (axial g k v B.b)) :=
    (axial_analytic hg k v).continuousAt.tendsto.comp tendsto_snd
  simpa only [ranges,residual,sub_add_cancel,zero_add] using ha.add hb

end Box
end Hilbert16.Elimination
