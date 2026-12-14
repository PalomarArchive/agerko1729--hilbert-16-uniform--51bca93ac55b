module

public import Hilbert16.Flags.JetRing

@[expose] public section

/-! Analytic substitution at a finite limiting tuple and regular
implicit restriction in the differential subring. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
open Scales
variable {B : Box} (R : B.GermRing)

def Operates := ∀ {I : Type} [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ},
    (∀ i, (fun w => F w i) ∈ R.ring) → Tendsto F B.nearby (𝓝 b) → AnalyticAt ℝ s b → s ∘ F ∈ R.ring

variable {R} {I : Type} [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ}

theorem Layer.operation (ho : R.Operates) {k : ℕ} (h : ∀ i, R.Layer k (fun w => F w i))
    (ht : Tendsto F B.nearby (𝓝 b)) (hs : AnalyticAt ℝ s b) : R.Layer k (s ∘ F) := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨ho (fun i => (h i).1) ht hs,?_⟩
    filter_upwards [ht.eventually hs.eventually_analyticAt,eventually_all.mpr (fun i => (h i).2)] with w hs ha
    exact hs.comp (AnalyticAt.pi ha)
  | succ k ih =>
    have h₀ := fun i => (h i).1
    refine ⟨ih h₀ hs,fun v => ?_⟩
    let u := fun i => diff (fun w => F w i) v
    let e := fun i => (Pi.single i 1 : I → ℝ)
    let g := fun i => diff s (e i) ∘ F
    have hh : R.Layer k (∑ i,u i * g i) :=
      Layer.sum Finset.univ (fun i _ => ((h i).2 v).mul (ih h₀ (analytic_diff hs _)))
    refine hh.congr ?_
    filter_upwards [ht.eventually hs.eventually_analyticAt,eventually_all.mpr (fun i => (h i).base.2)] with w hs ha
    have hd := hasFDerivAt_pi.mpr (fun i => (ha i).differentiableAt.hasFDerivAt)
    have hc := hs.differentiableAt.hasFDerivAt.comp w hd
    have he : (fun i => u i w) = ∑ i,u i w • e i := by
      ext j
      simp [e,Pi.single_apply]
    rw [diff,hc.fderiv,ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ s (F w) (fun i => u i w)
    rw [he,map_sum]
    simp only [Pi.mul_apply,Finset.sum_apply,map_smul,smul_eq_mul,g,comp_apply,diff]

theorem operation (ho : R.Operates) (h : ∀ i, (fun w => F w i) ∈ R.full)
    (ht : Tendsto F B.nearby (𝓝 b)) (hs : AnalyticAt ℝ s b) : s ∘ F ∈ R.full :=
  fun k => Layer.operation ho (fun i => h i k) ht hs

lemma inverse (ho : R.Operates) {f : B.Scalar} {c : ℝ} (h : f ∈ R.full)
    (ht : Tendsto f B.nearby (𝓝 c)) (hc : c ≠ 0) : f⁻¹ ∈ R.full := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  exact operation ho (F := fun w _ => f w) (b := fun _ => c) (s := fun u => (p u)⁻¹)
    (fun _ => h) (tendsto_pi_nhds.mpr fun _ => ht) ((p.analyticAt _).inv hc)

theorem jet {F : B.Scalar} (hf : F ∈ R.full) (k : ℕ) (v : B.Y) :
    Scales.jet F k v ∈ R.full := by
  induction k with
  | zero => exact congr hf (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    refine congr (partials ih (0,v)) ?_
    filter_upwards [analytic hf,analytic ih] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)

theorem pull {A : B.Axis} {S : A.rest.GermRing} {u : A.rest.Scalar} {K : B.Scalar}
    (ho : R.Operates) (hK : K ∈ R.full) (h : A.RootGraph K u)
    (hp : ∀ f ∈ R.full, f ∘ A.plan u ∈ S.ring) {f : B.Scalar} (hf : f ∈ R.full) :
    f ∘ A.plan u ∈ S.full := by
  have ha := (analytic hK).filter_mono B.ranges_le_nearby
  obtain ⟨c,hc,ht⟩ := h.derivative_limit ha
  have hi := inverse ho (partials hK _) ht hc
  intro k
  induction k generalizing f with
  | zero =>
    refine ⟨hp f hf,?_⟩
    filter_upwards [h.near_analytic,h.nearby.eventually (analytic hf)] with w hu hf
    exact hf.comp ((A.analytic _).comp (analyticAt_id.prod hu))
  | succ k ih =>
    refine ⟨ih hf,fun v => ?_⟩
    have hv := (ih (R.full.mul_mem (R.full.neg_mem (partials hK (A.flat v))) hi)).congr (h.derivative ha v).symm
    refine ((ih (partials hf (A.flat v))).add (hv.mul (ih (partials hf (0,A.dir))))).congr ?_
    filter_upwards [h.near_analytic,h.nearby.eventually (analytic hf)] with w hu hf
    exact (Axis.diff_plan hu.differentiableAt hf.differentiableAt v).symm

end Hilbert16.Elimination.Box.GermRing

