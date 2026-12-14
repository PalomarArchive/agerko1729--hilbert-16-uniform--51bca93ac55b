module

public import Hilbert16.Transfer.ODE.Along

@[expose] public section

/-! The damped Volterra operator on the real unit interval
with a complex parameter. Its norm is at most the reciprocal
of the real part, independently of the imaginary part. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory

abbrev Time := Icc (0:ℝ) 1
abbrev Arc := C(Time,ℂ)

def run (u : Arc) (t : ℝ) := u (projIcc 0 1 zero_le_one t)

lemma continuous_run (u : Arc) : Continuous (run u) := u.continuous.comp continuous_projIcc

lemma run_eq (u : Arc) (t : Time) : run u t = u t := by simp [run]

def primitive : Arc →L[ℂ] Arc :=
  LinearMap.mkContinuous {
    toFun := fun u => ⟨fun t => ∫ s in 0..(t:ℝ), run u s,
      (intervalIntegral.continuous_primitive (continuous_run u).intervalIntegrable 0).comp continuous_subtype_val⟩
    map_add' := fun u v => ContinuousMap.ext fun t =>
      intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _) ((continuous_run v).intervalIntegrable _ _)
    map_smul' := fun c u => ContinuousMap.ext fun t => intervalIntegral.integral_smul c (run u)
  } 1 (by
    intro u
    rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
      (fun s _ => u.norm_coe_le_norm _)).trans ?_
    rw [sub_zero,abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.2.2)

def clock : Arc := ⟨fun t => ((t:ℝ):ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

def wave (q : ℂ) := substitute Complex.exp (q • clock)

lemma wave_apply (q) (t : Time) : wave q t = Complex.exp (q*(t:ℝ)) :=
  substitute_apply (fun _ => Complex.continuous_exp.continuousAt) _

lemma wave_hol (q : ℂ) : AnalyticAt ℂ wave q := by
  have ht := (substitution (u := q • clock) (f := Complex.exp) fun t => analyticAt_cexp).1
  exact ht.comp_of_eq (analyticAt_id.smul analyticAt_const) rfl

lemma norm_wave (q) (t : Time) : ‖wave q t‖ = Real.exp (q.re*t) := by
  simp [wave_apply,Complex.norm_exp,Complex.mul_re]

lemma wave_le {q : ℂ} (hq : 0 ≤ q.re) : ‖wave (-q)‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro t
  rw [norm_wave,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2.1

def volterra (q : ℂ) (u : Arc) := wave (-q) * primitive (wave q * u)

lemma integral_exp {d t : ℝ} (hd : 0 < d) :
    (∫ s in 0..t, Real.exp (d*s)) = (Real.exp (d*t)-1)/d := by
  have hh (x) : HasDerivAt (fun s => Real.exp (d*s)/d) (Real.exp (d*x)) x := by
    simpa [hd.ne'] using (((hasDerivAt_id x).const_mul d).exp.div_const d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [sub_div]

lemma norm_primitive_wave (q : ℂ) (u : Arc) (t : Time) (h : 0 < q.re) :
    ‖primitive (wave q * u) t‖ ≤ (Real.exp (q.re*t)-1)/q.re * ‖u‖ := by
  have hc : Continuous (fun s => Real.exp (q.re*s)*‖u‖) := by fun_prop
  have ht : ∀ s ∈ Ioc (0:ℝ) t, ‖run (wave q*u) s‖ ≤ Real.exp (q.re*s)*‖u‖ := by
    intro s hs
    let v : Time := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖run (wave q*u) v‖ ≤ _
    rw [run_eq,ContinuousMap.mul_apply,norm_mul,norm_wave]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.exp_pos _).le
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall ht)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const,integral_exp h]

theorem volterra_bound {q : ℂ} (h : 0 < q.re) (u : Arc) : ‖volterra q u‖ ≤ ‖u‖/q.re := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [volterra,ContinuousMap.mul_apply,norm_mul,norm_wave,Complex.neg_re,neg_mul,Real.exp_neg]
  have hs := Real.exp_pos (q.re*t)
  rw [inv_mul_le_iff₀ hs]
  refine (norm_primitive_wave q u t h).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right h]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma volterra_sub (q : ℂ) (u v : Arc) : volterra q (u-v) = volterra q u - volterra q v := by
  simp [volterra,mul_sub]

theorem volterra_analytic (p : ℂ × Arc) : AnalyticAt ℂ (fun p : ℂ × Arc => volterra p.1 p.2) p := by
  have h : AnalyticAt ℂ (fun p : ℂ × Arc => wave p.1 * p.2) p := ((wave_hol _).comp analyticAt_fst).mul analyticAt_snd
  exact ((wave_hol _).comp analyticAt_fst.neg).mul ((primitive.analyticAt _).comp h)

end Hilbert16.Transfer.ODE

