module

public import Hilbert16.Insertion.ShiftRoot
public import Hilbert16.Flags.GraphDerivative
public import Hilbert16.Insertion.RestoreCore

@[expose] public section

/-! Compute all transverse derivatives in the displaced chart
before moving any input back to the centre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Scales
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)

def jacobian := diff (pivot C) (0,A.dir)

def iterate (f : B.Scalar) : ℕ → B.Scalar
  | 0 => f
  | n+1 => diff (iterate f n) (0,A.dir) / jacobian C

theorem pivot_eq {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) :
    pivot C (realize C q) = q.2 :=
  (congrFun (A.jets _) _).trans (C.chart.apply_restore hq)

theorem realize_analytic {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) : AnalyticAt ℝ (realize C) q :=
  (A.analytic _).comp (C.chart.analytic q hq)

theorem derivative_realize {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) :
    fderiv ℝ (realize C) q (0,1) = fderiv ℝ C.chart.box.root q (0,1) • (0,A.dir) := by
  have he := (A.has_put _).comp q (hasFDerivAt_fst.prodMk (C.chart.box.analytic_root q hq).differentiableAt.hasFDerivAt)
  change HasFDerivAt (realize C) _ q at he
  rw [he.fderiv]
  let a := fderiv ℝ C.chart.box.root q (0,1)
  change (0,A.e (0,a)) = a • (0,A.e (0,1))
  apply Prod.ext
  · simp
  change A.e (0,a) = a • A.e (0,1)
  rw [← map_smul]
  simp

theorem derivative_pull {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    {f : B.Scalar} (hf : DifferentiableAt ℝ f (realize C q)) :
    diff (f ∘ realize C) (0,1) q = fderiv ℝ C.chart.box.root q (0,1) * diff f (0,A.dir) (realize C q) := by
  unfold diff
  rw [fderiv_comp q hf (realize_analytic C hq).differentiableAt,ContinuousLinearMap.comp_apply,
    derivative_realize C hq,map_smul]
  rfl

theorem jacobian_inverse {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    (hk : DifferentiableAt ℝ (pivot C) (realize C q)) :
    fderiv ℝ C.chart.box.root q (0,1) * jacobian C (realize C q) = 1 := by
  have ht : (pivot C ∘ realize C) =ᶠ[𝓝 q] Prod.snd :=
    (C.chart.box.openSet.eventually_mem hq).mono fun _ h => pivot_eq C h
  rw [jacobian,← derivative_pull C hq hk,diff,ht.fderiv_eq,hasFDerivAt_snd.fderiv]
  rfl

theorem analytic_iterate {z} (hk : AnalyticAt ℝ (pivot C) z) (hn : jacobian C z ≠ 0)
    {f : B.Scalar} (hf : AnalyticAt ℝ f z) (n : ℕ) : AnalyticAt ℝ (iterate C f n) z := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (analytic_diff ih _).div (analytic_diff hk _) hn

theorem derivative_tower {f : B.Scalar} (n : ℕ) {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    (hk : AnalyticAt ℝ (pivot C) (realize C q)) (hf : AnalyticAt ℝ f (realize C q)) :
    (reverse (f ∘ realize C)).derivative n q = iterate C f n (realize C q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have he : (reverse (f ∘ realize C)).derivative n =ᶠ[𝓝 q] iterate C f n ∘ realize C := by
      filter_upwards [C.chart.box.openSet.eventually_mem hq,
        (realize_analytic C hq).continuousAt.eventually (hk.eventually_analyticAt.and hf.eventually_analyticAt)]
        with z hz ha
      exact ih hz ha.1 ha.2
    have hj := jacobian_inverse C hq hk.differentiableAt
    have hn : jacobian C (realize C q) ≠ 0 := by intro h; rw [h,mul_zero] at hj; exact zero_ne_one hj
    have ha := (analytic_iterate C hk hn hf n).differentiableAt
    change diff ((reverse (f ∘ realize C)).derivative n) (0,1) q = _
    unfold diff
    rw [he.fderiv_eq]
    change diff (iterate C f n ∘ realize C) (0,1) q = diff (iterate C f n) (0,A.dir) (realize C q) / _
    rw [derivative_pull C hq ha,eq_div_iff hn,mul_right_comm,hj,one_mul]

end Hilbert16.Insertion
