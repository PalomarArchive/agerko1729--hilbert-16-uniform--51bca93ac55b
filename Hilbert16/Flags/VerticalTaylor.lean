module

public import Hilbert16.Flags.SeedSize

@[expose] public section

/-! The only antiholomorphic defect of a finite vertical
Taylor expansion is the horizontal derivative of its last term. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Vertical
open TrialSegment CauchyGreen
variable (f : ℝ → ℂ) (c : ℂ) (j k : ℕ) (z : ℂ)

def term := divided j z.im • (c * iteratedDeriv k f z.re)
def column (a : ℂ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℂ ℂ a

lemma smooth (h : AnalyticAt ℝ f z.re) : AnalyticAt ℝ (term f c j k) z := by
  have hk : AnalyticAt ℝ (iteratedDeriv k f) z.re := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact h
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  exact (((imCLM.analyticAt z).pow j).div_const).smul
    (analyticAt_const.mul (hk.comp_of_eq (reCLM.analyticAt z) rfl))

lemma derivative (h : AnalyticAt ℝ f z.re) :
    fderiv ℝ (term f c j k) z = column reCLM (term f c j (k+1) z) +
      if j = 0 then 0 else column imCLM (term f c (j-1) k z) := by
  have hk : AnalyticAt ℝ (iteratedDeriv k f) z.re := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact h
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  have ht : HasFDerivAt (fun w : ℂ => c*iteratedDeriv k f w.re) (column reCLM (c*iteratedDeriv (k+1) f z.re)) z := by
    rw [iteratedDeriv_succ]
    exact ((hk.differentiableAt.hasDerivAt.const_mul c).hasFDerivAt.comp z reCLM.hasFDerivAt)
  cases j with
  | zero =>
    have he : term f c 0 k = fun w : ℂ => c*iteratedDeriv k f w.re := by ext;simp [term,divided]
    rw [he,ht.fderiv]
    simp [term,divided]
  | succ j =>
    have hu := ((divided_deriv j z.im).hasFDerivAt.comp z imCLM.hasFDerivAt).smul ht
    change HasFDerivAt (term f c (j+1) k) _ z at hu
    rw [hu.fderiv,ite_eq_right (by omega),Nat.add_sub_cancel]
    ext w
    change divided (j+1) z.im • (w.re • (c*iteratedDeriv (k+1) f z.re)) +
      (w.im*divided j z.im) • (c*iteratedDeriv k f z.re) =
      w.re • (divided (j+1) z.im • (c*iteratedDeriv (k+1) f z.re)) +
      w.im • (divided j z.im • (c*iteratedDeriv k f z.re))
    rw [smul_comm _ w.re,mul_smul]

def field (f : ℝ → ℂ) (N : ℕ) := ∑ j ∈ Finset.range (N+1),term f (Complex.I^j) j j

lemma analytic (h : AnalyticAt ℝ f z.re) : AnalyticAt ℝ (field f k) z :=
  Finset.analyticAt_sum _ fun _ _ => smooth _ _ _ _ _ h

theorem defect (h : AnalyticAt ℝ f z.re) :
    dbar (field f k) z = term f (Complex.I^k/2) k (k+1) z := by
  induction k with
  | zero =>
    simp only [field,zero_add,Finset.sum_range_one,dbar,derivative _ _ _ _ _ h,ite_true,add_zero]
    change ((1:ℂ).re • _ + Complex.I * (Complex.I.re • _))/2 = _
    simp only [one_re,I_re,one_smul,zero_smul,mul_zero,add_zero,term,real_smul]
    ring
  | succ k ih =>
    have hh : field f (k+1) = field f k + term f (Complex.I^(k+1)) (k+1) (k+1) := Finset.sum_range_succ _ _
    rw [hh,dbar,fderiv_add (analytic _ _ _ h).differentiableAt (smooth _ _ _ _ _ h).differentiableAt,
      derivative _ _ _ _ _ h,ite_eq_right (by omega),Nat.add_sub_cancel]
    simp only [add_apply]
    change (_ + ((1:ℂ).re • _ + (1:ℂ).im • _) + Complex.I * (_ + (Complex.I.re • _ + Complex.I.im • _)))/2 = _
    simp only [one_re,one_im,I_re,I_im,one_smul,zero_smul,add_zero,zero_add,term,real_smul,pow_succ] at ih ⊢
    unfold dbar at ih
    linear_combination ih + (divided k z.im:ℂ)*Complex.I^k*iteratedDeriv (k+1) f z.re/2*I_mul_I

end Hilbert16.Flags.Vertical

namespace Hilbert16.Flags.BandRoot
lemma seed_field (H : ℂ × ℂ → ℂ) (d : ℕ) : seed H d = Vertical.field (along H) (d+2) := by
  funext z
  rw [Vertical.field,Finset.sum_apply,Finset.sum_range_succ',add_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Vertical.term,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rfl

end Hilbert16.Flags.BandRoot


