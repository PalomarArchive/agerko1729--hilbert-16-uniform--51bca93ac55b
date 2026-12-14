module

public import Hilbert16.Transfer.ODE.Lift

@[expose] public section

/-! Local analytic substitution along a nonconstant arc. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology Metric
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def scalar (s : C(X,ℝ)) : C(X,E) →L[ℂ] C(X,E) :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun x => (s x:ℂ) • u x,(Complex.continuous_ofReal.comp s.continuous).smul u.continuous⟩
    map_add' := fun u v => ContinuousMap.ext fun x => smul_add (s x:ℂ) (u x) (v x)
    map_smul' := fun c u => ContinuousMap.ext fun x => smul_comm (s x:ℂ) c (u x)
  } ‖s‖ (by
    intro u
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change ‖(s t:ℂ) • u t‖ ≤ _
    rw [norm_smul,Complex.norm_real]
    exact mul_le_mul (s.norm_coe_le_norm _) (u.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

lemma scalar_apply (s : C(X,ℝ)) (u : C(X,E)) (x : X) : scalar s u x = (s x:ℂ) • u x := rfl

def cap (u : C(X,E)) (y : E) (r : ℝ) : C(X,ℝ) :=
  ⟨fun x => min 1 (max 0 (2 - dist (u x) y / r)),by fun_prop⟩

omit [CompactSpace X] [NormedSpace ℂ E] in
lemma cap_one {u : C(X,E)} {y r t} (hr : 0 < r) (ht : dist (u t) y ≤ r) : cap u y r t = 1 :=
  min_eq_left ((show 1 ≤ 2 - dist (u t) y / r by linarith [(div_le_one hr).mpr ht]).trans (le_max_right _ _))

omit [CompactSpace X] [NormedSpace ℂ E] in
lemma cap_size {u : C(X,E)} {y r t} (hr : 0 < r) : |cap u y r t| * dist (u t) y ≤ 2*r := by
  have hs : 0 ≤ cap u y r t := le_min zero_le_one (le_max_left _ _)
  rw [abs_of_nonneg hs]
  by_cases ht : dist (u t) y ≤ 2*r
  · exact (mul_le_of_le_one_left dist_nonneg (min_le_left _ _)).trans ht
  have h : 2 - dist (u t) y / r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr (le_of_not_ge ht))
  have hc : cap u y r t = 0 := by simp [cap,h]
  rw [hc,zero_mul]
  positivity

lemma patch [CompleteSpace F] {u : C(X,E)} {f : E → F} {y : E} (h : AnalyticAt ℂ f y) :
    ∃ r > (0:ℝ), ∃ g : C(X,E) → C(X,F), AnalyticAt ℂ g u ∧
      ∀ᶠ v in 𝓝 u, ∀ t, dist (u t) y < r → g v t = f (v t) := by
  obtain ⟨g,hg,hh⟩ := local_lift (X := X) h
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hh)
  let r := R/4
  have hr : 0 < r := by positivity
  let y' := ContinuousMap.const X y
  let A := scalar (E := E) (cap u y r)
  let P := fun v => A (v-y') + y'
  have hp : AnalyticAt ℂ P u := ((A.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  have hn : dist (P u) y' < R := by
    refine lt_of_le_of_lt (b := 2*r) ?_ (by unfold r; linarith)
    rw [dist_eq_norm_sub,show P u - y' = A (u-y') by unfold P; abel,
      ContinuousMap.norm_le _ (by positivity)]
    intro t
    change ‖(cap u y r t:ℂ) • (u t-y)‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm_sub]
    exact cap_size hr
  refine ⟨r,hr,g ∘ P,(h hn).1.comp hp,?_⟩
  filter_upwards [hp.continuousAt.eventually (isOpen_ball.mem_nhds hn)] with v hv t ht
  change g (P v) t = _
  rw [(h hv).2]
  change f ((cap u y r t:ℂ) • (v t-y) + y) = _
  rw [cap_one hr ht.le,Complex.ofReal_one,one_smul,sub_add_cancel]

end Hilbert16.Transfer.ODE

