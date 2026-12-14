module

public import Hilbert16.Transfer.ODE.Line

@[expose] public section

/-! Straight complex segments and differentiation with respect
to the initial endpoint. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

open ODE

def path (z v : ℂ) (t : ℝ) := z+v*t

@[simp] lemma path_zero (z v : ℂ) : path z v 0 = z := by simp [path]
@[simp] lemma path_one (z v : ℂ) : path z v 1 = z+v := by simp [path]
@[simp] lemma path_path (z v : ℂ) (t x : ℝ) : path (path z v t) v x = path z v (t+x) := by
  simp [path,mul_add,add_assoc]

lemma path_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (path z v) v t := by
  unfold path
  simpa only [mul_one] using ((ofReal_deriv t).const_mul v).const_add z

def segment (v : ℂ) (f : ℂ → ℂ) (z : ℂ) := v * integral (substitute f (ContinuousMap.const _ z + v • clock))

variable (h : ∀ t : Time, AnalyticAt ℂ f (path z v t))
include h

lemma segment_bound (hm : ∀ t : Time, ‖f (path z v t)‖ ≤ M) : ‖segment v f z‖ ≤ ‖v‖*M := by
  rw [segment,norm_mul]
  gcongr
  refine (integral_bound _).trans ((ContinuousMap.norm_le _ ((norm_nonneg _).trans (hm left))).mpr fun t => ?_)
  rw [substitute_apply (u := ContinuousMap.const _ z + v • clock) (fun t => (h t).continuousAt)]
  exact hm t

lemma segment_FTC (hf : ∀ t : Time, HasDerivAt g (f (path z v t)) (path z v t)) :
    segment v f z = g (z+v) - g z := by
  let u := ContinuousMap.const Time z + v • clock
  have hh (t : Time) : HasDerivAt (fun t => g (path z v t)) ((v • substitute f u) t) (t:ℝ) := by
    refine ((hf t).comp (t:ℝ) (path_deriv z v t)).congr_deriv ?_
    rw [ContinuousMap.smul_apply,substitute_apply (u := u) (fun t => (h t).continuousAt)]
    exact mul_comm _ _
  simpa only [map_smul,smul_eq_mul,path_one,path_zero,segment] using integral_FTC hh

lemma segment_deriv : HasDerivAt (segment v f) (f (z+v) - f z) z := by
  let u := ContinuousMap.const Time z + v • clock
  have hh : HasDerivAt (fun y : ℂ => ContinuousMap.const Time y + v • clock) (1:Arc) z :=
    by
      have hp : (fun y : ℂ => ContinuousMap.const Time y) = (fun y : ℂ => y • (1:Arc)) := by
        ext y t; simp
      have hk : HasDerivAt (fun y : ℂ => ContinuousMap.const Time y) (1:Arc) z := by
        rw [hp]; simpa only [one_smul] using (hasDerivAt_id' z).smul_const (1:Arc)
      exact hk.add_const _
  have hs := ((substitution (u := u) h).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z hh)
  refine ((integral.hasFDerivAt.comp_hasDerivAt z hs).const_mul v).congr_deriv ?_
  have hp (t : Time) : AnalyticAt ℂ (deriv f) (path z v t) := (h t).deriv
  rw [← segment_FTC hp (fun t => (h t).differentiableAt.hasDerivAt)]
  unfold segment
  congr 2
  refine ContinuousMap.ext fun t => ?_
  rw [substitution_deriv (u := u) h,substitute_apply (u := u) (fun t => (hp t).continuousAt)]
  rfl

end Hilbert16.Transfer.Sector

