module

public import Hilbert16.Flags.Complexify

@[expose] public section

/-! Conjugation of all inputs and the output of a scalar
holomorphic germ preserves the radius bound on the Taylor coefficients. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V]
  [StarModule ℂ V] [NormedStarGroup V] {k : ℕ}

omit [NormedSpace ℂ V] [StarModule ℂ V] [NormedStarGroup V] in
private lemma update_star [DecidableEq (Fin k)] (u : Fin k → V) (i : Fin k) (x : V) :
    star ∘ update u i x = update (star ∘ u) i (star x) := by
  funext j
  by_cases h : j=i
  · subst j; simp
  simp [Function.update_of_ne h]

def conjugateTerms (H : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ where
  toFun u := star (H (star ∘ u))
  map_update_add' u i x y := by
    simp only [update_star,star_add,H.map_update_add]
  map_update_smul' u i c x := by
    simp only [update_star,star_smul,H.map_update_smul,star_star]
  cont := by
    change Continuous fun u : Fin k → V => star (H (star ∘ u))
    exact continuous_star.comp (H.cont.comp (continuous_pi fun j => continuous_star.comp (continuous_apply j)))

lemma norm_conjugateTerms (H : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ) :
    ‖conjugateTerms H‖ ≤ ‖H‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg H) fun u => ?_
  change ‖star (H (star ∘ u))‖ ≤ _
  simpa only [comp_apply,norm_star] using H.le_opNorm (star ∘ u)

theorem analytic_star {f : V → ℂ} {x : V} (hf : AnalyticAt ℂ f (star x)) :
    AnalyticAt ℂ (star ∘ f ∘ star) x := by
  obtain ⟨P,hP⟩ := hf
  let Q : FormalMultilinearSeries ℂ V ℂ := fun k => conjugateTerms (P k)
  obtain ⟨r,hr,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.radius_pos
  obtain ⟨C,_,hC⟩ := P.norm_mul_pow_le_of_lt_radius ht
  have hr : 0 < Q.radius := hr.trans_le (Q.le_radius_of_bound C fun k =>
    (mul_le_mul_of_nonneg_right (norm_conjugateTerms (P k)) (by positivity)).trans (hC k))
  have hQ := (Q.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have ha : AnalyticAt ℂ (fun y => Q.sum (y-x)) x :=
    hQ.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)
  refine ha.congr ?_
  have hx : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 x)).sub_const x
  filter_upwards [(continuous_star.tendsto x).eventually hP.eventually_hasSum_sub,hx.eventually hQ.eventually_hasSum] with y hp hq
  rw [zero_add] at hq
  apply hq.unique
  change HasSum (fun k => star (P k (fun _ => star (y-x)))) (star (f (star y)))
  rw [star_sub]
  exact hp.mapL Complex.conjCLE.toContinuousLinearMap

end Hilbert16.Flags.Complexify
