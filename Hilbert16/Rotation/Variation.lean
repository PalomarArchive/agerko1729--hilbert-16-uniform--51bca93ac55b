module

public import Hilbert16.Rotation.Basic
public import Dulac.Periodic.Variation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Transverse variation under rotation (§3.3, Step 1)

The signed area of the velocity and the parameter variation starts at
zero. After multiplication by the integrating factor for minus the
divergence, its derivative is strictly positive.
-/

open Dulac Set Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Rotation

noncomputable section

def trace (M : Plane →L[ℝ] Plane) : ℝ := (M (1,0)).1 + (M (0,1)).2

theorem det_trace (M : Plane →L[ℝ] Plane) (u w : Plane) :
    det (M u) w + det u (M w) = trace M * det u w := by
  have he (v : Plane) : M v = v.1 • M (1,0) + v.2 • M (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he u,he w]
  simp [trace,det]
  ring

variable {X : Plane → Plane} {u : Plane × ℝ → Plane} {t : ℝ}

def variation (u : Plane × ℝ → Plane) (t : ℝ) :=
  fderiv ℝ u (0,t) ((0,1),0)

/-- Differentiation of the equation in the parameter direction.
The two second derivatives commute by analyticity. -/
theorem variation_deriv (hX : DifferentiableAt ℝ X (u (0,t)))
    (hu : ∀ᶠ q in 𝓝 (0 : Plane), AnalyticAt ℝ u (q,t) ∧
      HasDerivAt (fun s => u (q,s)) (rotate X q.2 (u (q,t))) t) :
    HasDerivAt (variation u) (fderiv ℝ X (u (0,t)) (variation u t) + J (X (u (0,t)))) t := by
  have h := hu.self_of_nhds.1
  let K (w x : Plane × ℝ) := fderiv ℝ u x w
  have hK (w : Plane × ℝ) : HasFDerivAt (K w)
      ((ContinuousLinearMap.apply ℝ Plane w).comp (fderiv ℝ (fderiv ℝ u) (0,t))) (0,t) :=
    (ContinuousLinearMap.apply ℝ Plane w).hasFDerivAt.comp _ h.fderiv.differentiableAt.hasFDerivAt
  let c := fun μ : ℝ => ((0,μ) : Plane)
  have hc : HasDerivAt c (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hk := hc.prodMk (hasDerivAt_const 0 t)
  have he : (fun μ => K (0,1) (c μ,t)) =ᶠ[𝓝 0] (fun μ => rotate X μ (u (c μ,t))) :=
    (hc.continuousAt.tendsto.eventually hu).mono fun _ h =>
      (Dulac.Periodic.time_derivative h.1.differentiableAt).unique h.2
  have h₁ := (hK (0,1)).comp_hasDerivAt_of_eq 0 hk rfl
  have hz : HasDerivAt (fun μ => X (u (c μ,t))) (fderiv ℝ X (u (0,t)) (variation u t)) 0 :=
    (hX.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq 0 hk rfl
  have hj : DifferentiableAt ℝ (fun μ => J (X (u (c μ,t)))) 0 :=
    hz.differentiableAt.snd.neg.prodMk hz.differentiableAt.fst
  have h₂ : HasDerivAt (fun μ => rotate X μ (u (c μ,t)))
      (fderiv ℝ X (u (0,t)) (variation u t) + J (X (u (0,t)))) 0 := by
    refine (hz.add ((hasDerivAt_id' 0).smul hj.hasDerivAt)).congr_deriv ?_
    simp [c,show ((0,0) : Plane) = 0 from rfl]
  have hv := h₁.unique (h₂.congr_of_eventuallyEq he)
  have ht := (hK ((0,1),0)).comp_hasDerivAt t ((hasDerivAt_const t (0:Plane)).prodMk (hasDerivAt_id' t))
  refine ht.congr_deriv ?_
  exact ((h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega (0,1) ((0,1),0)).trans hv

theorem det_variation_pos {γ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hX : AnalyticOnNhd ℝ X univ)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hn : ∀ t, X (γ t) ≠ 0)
    (href : ∀ t ∈ Icc 0 T, u (0,t) = γ t)
    (hu : ∀ t ∈ Icc 0 T, ∀ᶠ q in 𝓝 (0 : Plane), AnalyticAt ℝ u (q,t) ∧
      HasDerivAt (fun s => u (q,s)) (rotate X q.2 (u (q,t))) t)
    (h₀ : variation u 0 = 0) : 0 < det (X (γ T)) (variation u T) := by
  let v := fun t => X (γ t)
  let w := fun t => det (v t) (variation u t)
  let a := fun t => trace (fderiv ℝ X (γ t))
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := (hX _ (mem_univ (γ t))).fderiv.continuousAt.comp (hγ t).continuousAt
    exact (hd.clm_apply continuousAt_const).fst.add (hd.clm_apply continuousAt_const).snd
  let z := fun t => ∫ s in 0..t, a s
  have hz (t : ℝ) : HasDerivAt z (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hw (t) (ht : t ∈ Icc 0 T) : HasDerivAt w (a t * w t + det (v t) (J (v t))) t := by
    have hd := (hX _ (mem_univ (γ t))).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have du := variation_deriv (hX _ (mem_univ (u (0,t)))).differentiableAt (hu t ht)
    rw [href t ht] at du
    refine (det_deriv hd du).congr_deriv ?_
    have he := det_trace (fderiv ℝ X (γ t)) (v t) (variation u t)
    simp only [v,w,a,comp_apply,det,Prod.fst_add,Prod.snd_add] at he ⊢
    linear_combination he
  let W := fun t => Real.exp (-z t) * w t
  have hW (t) (ht : t ∈ Icc 0 T) : HasDerivAt W (Real.exp (-z t) * det (v t) (J (v t))) t :=
    (((hz t).neg.exp).mul (hw t ht)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hm : StrictMonoOn W (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(hW t (interior_subset ht)).deriv]; exact mul_pos (Real.exp_pos _) (det_J_pos (hn t)))
  have hp := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  rw [show W 0 = 0 by simp [W,w,h₀,det]] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

end
end Hilbert16.Rotation
