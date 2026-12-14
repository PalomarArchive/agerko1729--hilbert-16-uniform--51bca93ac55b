module

public import Hilbert16.Transfer.ODE.Stable

@[expose] public section

/-! Integrating factors for complex-valued equations in real time. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory

def signal (q : ℂ) (t : ℝ) := Complex.exp (q*t)

@[simp] lemma signal_zero (q) : signal q 0 = 1 := by simp [signal]

@[simp] lemma signal_cancel (q t) : signal (-q) t * signal q t = 1 := by
  simp [signal,← Complex.exp_add]

lemma signal_deriv (q t) : HasDerivAt (signal q) (q * signal q t) t := by
  have h := ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul q).cexp
  unfold signal
  simpa [mul_comm] using h

def evolve (q a : ℂ) (v : Arc) (t : ℝ) :=
  signal (-q) t * (a + ∫ s in 0..t,run (wave q * v) s)

@[simp] lemma evolve_zero (q a v) : evolve q a v 0 = a := by simp [evolve]

lemma evolve_eq (q a v) (t : Time) : evolve q a v t = (a • wave (-q) + volterra q v) t := by
  change _ = a * wave (-q) t + wave (-q) t * (∫ s in 0..(t:ℝ),run (wave q*v) s)
  rw [wave_apply,evolve,signal,mul_add,mul_comm a]

lemma evolve_deriv (q a v) (t : Time) :
    HasDerivAt (evolve q a v) (-q*evolve q a v t+v t) (t:ℝ) := by
  have hc := continuous_run (wave q*v)
  have ht := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((signal_deriv (-q) t).mul (ht.const_add a)).congr_deriv ?_
  rw [run_eq,ContinuousMap.mul_apply,wave_apply]
  change _ + signal (-q) t * (signal q t * v t) = _
  rw [← mul_assoc (signal _ _),signal_cancel,one_mul,evolve,mul_assoc]

lemma evolve_unique {f : ℝ → ℂ} {q a : ℂ} {v : Arc} (h₀ : f 0 = a)
    (h : ∀ t : Time, HasDerivAt f (-q*f t + v t) (t:ℝ)) (t : Time) : f t = evolve q a v t := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (t:ℝ)) :
      HasDerivAt (fun s => signal q s * f s) (run (wave q*v) s) s := by
    rw [uIcc_of_le t.2.1] at hs
    let w : Time := ⟨s,hs.1,hs.2.trans t.2.2⟩
    refine ((signal_deriv q s).mul (h w)).congr_deriv ?_
    change _ = run (wave q*v) w
    rw [run_eq,ContinuousMap.mul_apply,wave_apply]
    unfold w signal
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_run _).intervalIntegrable _ _)
  rw [evolve,he,signal_zero,one_mul,h₀,add_sub_cancel,← mul_assoc,signal_cancel,one_mul]

lemma volterra_add (q : ℂ) (u v : Arc) : volterra q (u+v) = volterra q u + volterra q v := by
  simp [volterra,mul_add]

open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {g : State P → ℂ} {q a : P → ℂ} {U : Set P} {R M : ℝ} {p : P} {u v r : Arc}

lemma Stable.actual (H : Stable g q a U R M) (hp : p ∈ U) (hu : ‖u‖ ≤ R) (he : step g q a (p,u) = u) :
    ∃ f : ℝ → ℂ, f 0 = a p ∧ ∀ t : Time, f t = u t ∧
      HasDerivAt f (-q p*f t + g (p,clock t,f t)) (t:ℝ) := by
  let f := evolve (q p) (a p) (velocity g (p,u))
  have ht (t : Time) : f t = u t := (evolve_eq _ _ _ t).trans (DFunLike.congr_fun he t)
  refine ⟨f,evolve_zero _ _ _,fun t => ⟨ht t,?_⟩⟩
  have hd := evolve_deriv (q p) (a p) (velocity g (p,u)) t
  rw [velocity_eq (H.trace_hol hp hu),← ht t] at hd
  exact hd

theorem Stable.compare (H : Stable g q a U R M) (hp : p ∈ U) (hu : ‖u‖ ≤ R) (he : step g q a (p,u) = u)
    {f : ℝ → ℂ} (h₀ : f 0 = a p) (hb : ∀ t : Time, ‖f t‖ ≤ R)
    (hd : ∀ t : Time, HasDerivAt f (-q p*f t + g (p,clock t,f t) + r t) (t:ℝ)) (t : Time) :
    ‖u t - f t‖ ≤ 2*(‖r‖/(q p).re) := by
  let v : Arc := ⟨fun t => f t,continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hv : ‖v‖ ≤ R := (ContinuousMap.norm_le _ H.pos.le).mpr hb
  let w := velocity g (p,v)
  have hh (t : Time) : HasDerivAt f (-q p*f t+(w+r) t) (t:ℝ) := by
    rw [ContinuousMap.add_apply,show w t = g (p,clock t,f t) from velocity_eq (H.trace_hol hp hv) t,
      ← add_assoc]
    exact hd t
  have hx : v = step g q a (p,v) + volterra (q p) r := by
    unfold step
    rw [add_assoc,← volterra_add]
    exact ContinuousMap.ext fun t => (evolve_unique h₀ hh t).trans (evolve_eq _ _ _ t)
  exact ((u-v).norm_coe_le_norm t).trans (H.residual hp hu hv he hx)

end Hilbert16.Transfer.ODE

