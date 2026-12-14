module

public import Hilbert16.Transfer.Clusters.Deletion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! A simplex bound valid for all clusters and all complex clocks. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}

lemma integral_power {u : Arc} {C : ℝ} {n : ℕ} (h : ∀ t : Time, ‖u t‖ ≤ C*(t:ℝ)^n) :
    ‖integral u‖ ≤ C/(n+1) := by
  have ht : ∀ s ∈ Ioc (0:ℝ) 1, ‖run u s‖ ≤ C*s^n := by
    intro s hs
    let a : Time := ⟨s,hs.1.le,hs.2⟩
    change ‖run u a‖ ≤ _
    rw [run_eq]
    exact h a
  have hc : Continuous (fun t : ℝ => C*t^n) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall ht)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  simp [intervalIntegral.integral_const_mul,integral_pow,div_eq_mul_inv]

def total (a : Charge) (c z : ℂ) := (value a c*z).re

@[simp] lemma total_time (a : Charge) (c z : ℂ) (t : Time) :
    total a c (z*clock t) = total a c z*(t:ℝ) := by
  change (value a c * (z*(t:ℝ))).re = _
  simp [total,← mul_assoc,Complex.mul_re]

lemma exp_total (a : Charge) (c z : ℂ) : ‖Complex.exp (-value a c*z)‖ = Real.exp (-total a c z) := by
  rw [Complex.norm_exp,neg_mul,Complex.neg_re]
  rfl

theorem simplex {d : ℝ} (h : ∀ u ∈ a::l, d ≤ total u c z) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d)*‖z‖^l.length/l.length.factorial := by
  induction l generalizing a z d with
  | nil =>
    rw [single,exp_total]
    simpa using neg_le_neg (h a (by simp))
  | cons b l ih =>
    have ha := h a (by simp)
    let n := l.length
    let C := Real.exp (total a c z-d)*‖z‖^n/n.factorial
    let u := pull clock (source a (kernel (b::l))) (c,z)
    have hs (t : Time) := analytic_source a (entire (b::l) (c,z*clock t))
    have hu (t : Time) : ‖u t‖ ≤ C*(t:ℝ)^n := by
      have hi (v : Charge) (hv : v ∈ b::l) : d*t ≤ total v c (z*clock t) := by
        rw [total_time]
        exact mul_le_mul_of_nonneg_right (h _ (List.mem_cons_of_mem _ hv)) t.2.1
      have hb := ih hi
      have hd := mul_le_of_le_one_right (sub_nonneg.mpr ha) t.2.2
      have he : Real.exp (total a c z*t)*Real.exp (-(d*t)) ≤ Real.exp (total a c z-d) := by
        rw [← Real.exp_add,Real.exp_le_exp]; linarith
      unfold u
      rw [pull_eq hs,source,norm_mul,Complex.norm_exp,← total,total_time]
      refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
      rw [norm_mul,show ‖clock t‖ = (t:ℝ) by change ‖(↑(t:ℝ):ℂ)‖ = _; simp [abs_of_nonneg t.2.1],mul_pow]
      unfold C n
      have hp := t.2.1
      calc
        _ = (Real.exp (total a c z*t)*Real.exp (-(d*t))) * (‖z‖^l.length*(t:ℝ)^l.length/l.length.factorial) := by ring
        _ ≤ Real.exp (total a c z-d) * (‖z‖^l.length*(t:ℝ)^l.length/l.length.factorial) := by gcongr
        _ = _ := by ring
    have hv := integral_power hu
    change ‖Complex.exp (-value a c*z)*(0+line (source a (kernel (b::l))) (c,z))‖ ≤ _
    rw [zero_add,line,mean,one_mul,← mul_assoc,norm_mul,norm_mul,exp_total]
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    unfold C n
    rw [List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have he : Real.exp (-total a c z)*Real.exp (total a c z-d) = Real.exp (-d) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he,← div_div]
    ring

end Hilbert16.Transfer.Cluster

