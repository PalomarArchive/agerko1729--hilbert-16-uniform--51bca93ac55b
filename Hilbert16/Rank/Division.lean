module

public import Dulac.Dynamics.Passage
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Analytic division at a regular zero (Lemma 13.42)

We divide two germs by translating in one direction to the
hypersurface. The two difference quotients are analytic jointly
in the initial point and the signed translation length.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

private abbrev J := Icc (0:ℝ) 1

private def clip : ℝ → J := projIcc (0:ℝ) 1 zero_le_one

private def run (u : C(J,ℝ)) (t : ℝ) := u (clip t)

private theorem continuous_run (u : C(J,ℝ)) : Continuous (run u) :=
  u.continuous.comp continuous_projIcc

private def integralL : C(J,ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∫ t in (0:ℝ)..1, run u t
  map_add' u v := intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _)
    ((continuous_run v).intervalIntegrable _ _)
  map_smul' a u := intervalIntegral.integral_smul a (run u)

private def integral : C(J,ℝ) →L[ℝ] ℝ := integralL.mkContinuous 1 (by
  intro u
  have h : ‖integralL u‖ ≤ ‖u‖ * |(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => u.norm_coe_le_norm (clip t))
  simpa using h)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {x : X} {F G : X → ℝ}

omit [CompleteSpace X] in
theorem difference (v : X) (ha : AnalyticAt ℝ F x) :
    ∃ A : X × ℝ → ℝ, AnalyticAt ℝ A (x,0) ∧ A (x,0) = fderiv ℝ F x v ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), F (p.1 + p.2 • v) - F p.1 = p.2 * A p := by
  let a := fun y => fderiv ℝ F y v
  have haa : AnalyticAt ℝ a x := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.fderiv
  obtain ⟨U,hu,hu'⟩ := Dulac.AnalyticCurve.local_lift (X := J) haa
  let c : C(J,X) := ⟨fun t => (t:ℝ) • v,continuous_subtype_val.smul continuous_const⟩
  let L : X →L[ℝ] C(J,X) := ContinuousLinearMap.const ℝ J
  let k := fun p : X × ℝ => L p.1 + p.2 • c
  have hk : AnalyticAt ℝ k (x,0) :=
    ((L.analyticAt _).comp analyticAt_fst).add
      (analyticAt_snd.smul analyticAt_const)
  have hk₀ : k (x,0) = ContinuousMap.const J x := by simp [k,L]; rfl
  have hU := hu.comp_of_eq hk hk₀
  let A := integral ∘ U ∘ k
  have he : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ t ∈ J, run (U (k p)) t = a (p.1 + t • (p.2 • v)) := by
    filter_upwards [hk.continuousAt.tendsto.eventually (hk₀.symm ▸ hu')] with p hp t ht
    rw [run,hp]
    simp [k,L,c,clip,projIcc_of_mem _ ht,smul_smul,mul_comm]
  have haf : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ t ∈ J, AnalyticAt ℝ F (p.1+t • (p.2 • v)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    let f := fun q : (X × ℝ) × ℝ => q.1.1 + q.2 • (q.1.2 • v)
    have hc : ContinuousAt f ((x,0),t) := by unfold f; fun_prop
    have ht : f ((x,0),t) = x := by simp [f]
    exact hc.tendsto.eventually (ht.symm ▸ ha.eventually_analyticAt)
  have hzero : A (x,0) = a x := by
    change (∫ t in (0:ℝ)..1, run (U (k (x,0))) t) = a x
    have h : EqOn (run (U (k (x,0)))) (fun _ => a x) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simpa using he.self_of_nhds t ht
    rw [intervalIntegral.integral_congr h]
    simp
  refine ⟨A,(integral.analyticAt _).comp hU,hzero,?_⟩
  filter_upwards [he,haf] with p hp hF
  let g := fun t : ℝ => F (p.1+t • (p.2 • v))
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt g (p.2 * run (U (k p)) t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [hp _ ht]
    refine ((hF _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const (p.2 • v)).const_add p.1)).congr_deriv ?_
    simp [a]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_run _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hh
  change F (p.1 + p.2 • v) - F p.1 = p.2 * (∫ t in (0:ℝ)..1,run (U (k p)) t)
  simpa [g] using hh.symm

/-- Analytic F vanishing on the regular zero germ of G is a
multiple of G. A nonzero differential of F makes the factor a unit. -/
theorem mismatch_factor (hf : AnalyticAt ℝ F x) (hg : AnalyticAt ℝ G x)
    (h₀ : G x = 0) (hF : fderiv ℝ F x ≠ 0) (hG : fderiv ℝ G x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, G y = 0 → F y = 0) :
    ∃ W : X → ℝ, AnalyticAt ℝ W x ∧ W x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, F y = W y * G y := by
  have hv : ∃ v, fderiv ℝ G x v ≠ 0 := by
    by_contra! e
    exact hG (ContinuousLinearMap.ext e)
  obtain ⟨v,hv⟩ := hv
  let k := fun q : X × ℝ => q.1 + q.2 • v
  have hk : AnalyticAt ℝ k (x,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have hk₀ : k (x,0) = x := by simp [k]
  have hd : deriv (fun s => G (k (x,s))) 0 ≠ 0 := by
    have hh : HasDerivAt (fun s => k (x,s)) v 0 :=
      (((hasDerivAt_id' 0).smul_const v).const_add x).congr_deriv (one_smul _ _)
    exact (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh hk₀.symm).deriv.symm ▸ hv
  obtain ⟨s,hs₀,hs,he,_⟩ := Dulac.analytic_event (hg.comp_of_eq hk hk₀) hd
  let j := fun y => (y,s y)
  have hj : AnalyticAt ℝ j x := analyticAt_id.prod hs
  have hj₀ : j x = (x,0) := Prod.ext rfl hs₀
  have hl : Tendsto j (𝓝 x) (𝓝 (x,0)) := hj₀ ▸ hj.continuousAt.tendsto
  have hl' : Tendsto (k ∘ j) (𝓝 x) (𝓝 x) := by simpa only [hk₀] using hk.continuousAt.tendsto.comp hl
  obtain ⟨A,ha,_,hA⟩ := difference v hf
  obtain ⟨B,hb,hb₀,hB⟩ := difference v hg
  let W := fun y => A (j y) / B (j y)
  have hne : B (j x) ≠ 0 := by rw [hj₀,hb₀]; exact hv
  have hw : AnalyticAt ℝ W x := (ha.comp_of_eq hj hj₀).div (hb.comp_of_eq hj hj₀) hne
  have hw' : ∀ᶠ y in 𝓝 x, F y = W y * G y := by
    filter_upwards [he,hl'.eventually h,hl.eventually hA,hl.eventually hB,
      (hb.comp_of_eq hj hj₀).continuousAt.eventually_ne hne] with y h₁ h₂ ha' hb' hn
    have hgy : G (k (j y)) = 0 := h₁.trans ((congrArg G hk₀).trans h₀)
    have hfy : F (k (j y)) = 0 := h₂ hgy
    change F (k (j y)) - F y = s y * A (j y) at ha'
    change G (k (j y)) - G y = s y * B (j y) at hb'
    rw [hfy,zero_sub] at ha'
    rw [hgy,zero_sub] at hb'
    change B (j y) ≠ 0 at hn
    unfold W
    rw [div_mul_eq_mul_div,eq_div_iff hn]
    linear_combination A (j y) * hb' - B (j y) * ha'
  refine ⟨W,hw,?_,hw'⟩
  intro hzero
  apply hF
  have he := ((hw.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hw').fderiv
  simpa [hzero,h₀] using he

end
end Hilbert16.Holonomy
