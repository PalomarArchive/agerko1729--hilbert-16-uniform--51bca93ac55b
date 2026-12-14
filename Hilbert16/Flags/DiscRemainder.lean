module

public import Hilbert16.Flags.DiscTaylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-! Bounds on the finite Taylor polynomial and its remainder
on discs with height-damped antiholomorphic derivatives. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {g : ℂ → ℂ} {a r B : ℝ} {n : ℕ}

def rest (g : ℂ → ℂ) (a : ℂ) (k : ℕ) := (swap dslope a)^[k] g

def poly (g : ℂ → ℂ) (a : ℂ) (k : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range k,(z-a)^j*(iteratedDeriv j g a/(j.factorial:ℂ))

theorem rest_coeff {u : ℂ} (ha : AnalyticAt ℂ g u) (k : ℕ) :
    rest g u k u = iteratedDeriv k g u/(k.factorial:ℂ) := by
  have hh := (ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,zero_add,
    FormalMultilinearSeries.coeff_ofScalars] at hh
  exact hh.symm

theorem remainder {u : ℂ} (ha : AnalyticAt ℂ g u) (k : ℕ) (z : ℂ) :
    g z-poly g u k z = (z-u)^k*rest g u k z := by
  induction k with
  | zero => simp [poly,rest]
  | succ k ih =>
    have hd : (z-u)*rest g u (k+1) z = rest g u k z-rest g u k u := by
      rw [rest,iterate_succ_apply']
      exact sub_smul_dslope (rest g u k) u z
    rw [poly,Finset.sum_range_succ,← poly,← rest_coeff ha,pow_succ,mul_assoc,hd,sub_add_eq_sub_sub,ih,mul_sub]

theorem Bounds.iterate {k : ℕ} (h : Bounds g a r (n+k) B) :
    Bounds (rest g (a:ℂ) k) a r n ((cost r)^k*B) := by
  induction k generalizing g B with
  | zero => simpa [rest] using h
  | succ k ih =>
    have ht := ih h.divided
    rw [rest,iterate_succ_apply,pow_succ,mul_assoc]
    exact ht

theorem Bounds.remainder (h : Bounds g a r n B) {z : ℂ} (hz : z ∈ closedBall (a:ℂ) r) :
    ‖g z-poly g a n z‖ ≤ ‖z-(a:ℂ)‖^n*((cost r)^n*B) := by
  have hv := (show Bounds g a r (0+n) B from by simpa using h).iterate.value z hz
  rw [DiscEstimate.remainder h.analytic,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem Bounds.coefficient (h : Bounds g a r n B) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedDeriv k g a/(k.factorial:ℂ)‖ ≤ (cost r)^k*B := by
  have hv := (show Bounds g a r (n-k+k) B from by rwa [Nat.sub_add_cancel hk]).iterate.value _ (mem_closedBall_self h.pos.le)
  rwa [rest_coeff h.analytic] at hv

end Hilbert16.Flags.DiscEstimate

