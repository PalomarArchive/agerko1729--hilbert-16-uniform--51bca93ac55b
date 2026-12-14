module

public import Hilbert16.Transfer.ODE.Evolution
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Analytic weighted means over a continuous family of
dilations of a complex coordinate. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def left : Time := ⟨0,le_rfl,zero_le_one⟩
def right : Time := ⟨1,zero_le_one,le_rfl⟩

def integral : Arc →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ right).comp primitive

lemma integral_bound (u : Arc) : ‖integral u‖ ≤ ‖u‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := run u) (a := 0) (b := 1)
    (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)
  change ‖∫ s in (0:ℝ)..1, run u s‖ ≤ ‖u‖
  simpa using h

lemma integral_FTC {u : Arc} {f : ℝ → ℂ} (h : ∀ t : Time, HasDerivAt f (u t) (t:ℝ)) :
    integral u = f 1 - f 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ((continuous_run _).intervalIntegrable _ _)
  intro s hs
  change s ∈ uIcc (0:ℝ) 1 at hs
  rw [uIcc_of_le zero_le_one] at hs
  change HasDerivAt f (run u (⟨s,hs⟩:Time)) _
  rw [run_eq]
  exact h ⟨s,hs⟩

def dilation (a : Arc) : P × ℂ →L[ℂ] C(Time,P × ℂ) :=
  LinearMap.mkContinuous {
    toFun := fun w => ⟨fun t => (w.1,w.2*a t),continuous_const.prodMk (continuous_const.mul a.continuous)⟩
    map_add' := fun _ _ => ContinuousMap.ext fun t => by simp [add_mul]
    map_smul' := fun _ _ => ContinuousMap.ext fun t => by simp [mul_assoc]
  } (max 1 ‖a‖) (by
    intro u
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change max ‖u.1‖ ‖u.2*a t‖ ≤ _
    rw [norm_mul,mul_comm ‖u.2‖]
    exact max_le ((norm_fst_le _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
      (mul_le_mul ((a.norm_coe_le_norm _).trans (le_max_right _ _)) (norm_snd_le _) (norm_nonneg _) (by positivity)))

def slope (f : P × ℂ → ℂ) (w : P × ℂ) := fderiv ℂ f w (0,1)

lemma slope_hol {f : P × ℂ → ℂ} {w} (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (slope f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1):P × ℂ)).analyticAt _).comp h.fderiv

lemma slope_deriv {f : P × ℂ → ℂ} {p z} (h : AnalyticAt ℂ f (p,z)) :
    HasDerivAt (fun z => f (p,z)) (slope f (p,z)) z :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))

def pull (a : Arc) (f : P × ℂ → ℂ) (w : P × ℂ) := substitute f (dilation a w)
def mean (a b : Arc) (f : P × ℂ → ℂ) (w : P × ℂ) := integral (b * pull a f w)

variable {a b : Arc} {f : P × ℂ → ℂ} {p : P} {z : ℂ}
  (h : ∀ t : Time, AnalyticAt ℂ f (p,z*a t))
include h

lemma pull_eq (t : Time) : pull a f (p,z) t = f (p,z*a t) :=
  substitute_apply (fun t => (h t).continuousAt) _

lemma pull_hol : AnalyticAt ℂ (pull a f) (p,z) :=
  (substitution (u := dilation a (p,z)) h).1.comp ((dilation (P := P) a).analyticAt (p,z))

lemma pull_deriv : HasDerivAt (fun z => pull a f (p,z)) (a*pull a (slope f) (p,z)) z := by
  let A := dilation (P := P) a
  have hs := (substitution (u := A (p,z)) h).1
  have hd := (hs.differentiableAt.hasFDerivAt.comp (p,z) A.hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))
  refine hd.congr_deriv (ContinuousMap.ext fun t => ?_)
  change fderiv ℂ (substitute f) (A (p,z)) (A (0,1)) t = _
  rw [substitution_deriv (u := A (p,z)) h,ContinuousMap.mul_apply,pull_eq (fun t => slope_hol (h t))]
  have ht : A (0,1) t = (a t) • ((0,1):P × ℂ) := by change (0,1*a t) = _; simp
  rw [ht,map_smul]
  rfl

lemma mean_hol : AnalyticAt ℂ (mean a b f) (p,z) :=
  (integral.analyticAt _).comp (analyticAt_const.mul (pull_hol h))

lemma mean_deriv : HasDerivAt (fun z => mean a b f (p,z)) (integral (b*(a*pull a (slope f) (p,z)))) z :=
  integral.hasFDerivAt.comp_hasDerivAt _ ((pull_deriv h).const_mul b)

end Hilbert16.Transfer.ODE

