module

public import Hilbert16.Transfer.ODE.Integral

@[expose] public section

/-! A primitive along a straight complex segment.
The function is analytic jointly with all passive parameters. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def line (f : P × ℂ → ℂ) (w : P × ℂ) := w.2 * mean clock 1 f w

variable {a b : Arc} {f : P × ℂ → ℂ} {p : P} {z : ℂ}

lemma ofReal_deriv (t : ℝ) : HasDerivAt Complex.ofReal 1 t :=
  (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt

lemma mean_bound (h : ∀ t, AnalyticAt ℂ f (p,z*a t)) {M : ℝ}
    (hb : ∀ t, ‖b t * f (p,z*a t)‖ ≤ M) : ‖mean a b f (p,z)‖ ≤ M := by
  have ht := (norm_nonneg _).trans (hb left)
  refine (integral_bound _).trans ((ContinuousMap.norm_le _ ht).mpr fun t => ?_)
  rw [ContinuousMap.mul_apply,pull_eq h]; exact hb t

lemma mean_sub {g : P × ℂ → ℂ} (h : ∀ t, AnalyticAt ℂ f (p,z*a t)) (k : ∀ t, AnalyticAt ℂ g (p,z*a t)) :
    mean a b (f-g) (p,z) = mean a b f (p,z)-mean a b g (p,z) := by
  have hs : pull a (f-g) (p,z) = pull a f (p,z) - pull a g (p,z) := by
    refine ContinuousMap.ext fun t => ?_
    rw [pull_eq (f := f-g) (fun t => (h t).sub (k t)),ContinuousMap.sub_apply,pull_eq h,pull_eq k]
    rfl
  simp only [mean,hs,mul_sub,map_sub]

variable (h : ∀ t, AnalyticAt ℂ f (p,z*clock t))
include h

lemma line_hol : AnalyticAt ℂ (line f) (p,z) := analyticAt_snd.mul (mean_hol h)

lemma line_bound {M : ℝ} (hb : ∀ t, ‖f (p,z*clock t)‖ ≤ M) : ‖line f (p,z)‖ ≤ ‖z‖*M := by
  rw [line,norm_mul]
  exact mul_le_mul_of_nonneg_left (mean_bound h (by simpa using hb)) (norm_nonneg _)

lemma line_deriv : HasDerivAt (fun z => line f (p,z)) (f (p,z)) z := by
  let u := pull clock f (p,z)
  let v := clock * pull clock (slope f) (p,z)
  let g := fun t : ℝ => (t:ℂ) * f (p,z*t)
  have hd (t : Time) : HasDerivAt g ((u+z • v) t) (t:ℝ) := by
    have ht := (ofReal_deriv t).const_mul z
    have he := (slope_deriv (h t)).comp_of_eq (t:ℝ) ht rfl
    refine ((ofReal_deriv t).mul he).congr_deriv ?_
    simp only [Function.comp_apply,u,v,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      pull_eq h,pull_eq (fun t => slope_hol (h t)),smul_eq_mul]
    change 1*f (p,z*clock t)+clock t * (_ * (z*1)) = _
    ring
  have ht := integral_FTC hd
  simp only [map_add,map_smul,g,Complex.ofReal_zero,Complex.ofReal_one,mul_one,one_mul,zero_mul,sub_zero,
    smul_eq_mul] at ht
  refine ((hasDerivAt_id' z).mul (mean_deriv (b := 1) h)).congr_deriv ?_
  simpa only [mean,one_mul] using ht

end Hilbert16.Transfer.ODE

