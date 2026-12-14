module

public import Hilbert16.Flags.SpanSamples

@[expose] public section

/-! Varying a trial target in a real ordinary direction changes
its interpolant by a scalar Gaussian of high contact. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ}

lemma weights_shift (k : ℕ) (h q : ℝ) (u t : ℂ) :
    weights k (h,u+t*q) = weights k (h,u)+q • weights k (h,t) := by
  have he : (u+t*q)/axis k h = u/axis k h+(q:ℂ)*(t/axis k h) := by ring
  apply Prod.ext <;> simp [weights,he,add_div,mul_div_assoc]

lemma amend_shift (j k : ℕ) (u q : ℝ) (a b : ℝ × ℝ) (z : ℂ) :
    amend j k u (a + q • b) z = amend j k u a z + amend j k u b z * q := by
  simp only [amend,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,ofReal_add,ofReal_mul]
  ring

def coreFactor (u : ℂ) (a : ℝ × ℝ) (z : ℂ) :=
  (a.1+(z-u)*a.2)*Complex.exp (-(z-u)^2)

lemma coreFactor_analytic (u : ℂ) (a : ℝ × ℝ) (z : ℂ) : AnalyticAt ℂ (coreFactor u a) z := by
  unfold coreFactor;fun_prop

lemma coreFactor_base (u : ℂ) (a : ℝ × ℝ) : coreFactor u a u = a.1 := by simp [coreFactor]

lemma coreFactor_deriv (u : ℂ) (a : ℝ × ℝ) : HasDerivAt (coreFactor u a) (a.2:ℂ) u := by
  have h := (hasDerivAt_id' u).sub_const u
  have hh := ((h.mul_const (a.2:ℂ)).const_add (a.1:ℂ)).mul (h.pow 2).neg.cexp
  exact hh.congr_deriv (by simp)

lemma amend_factor (k : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    amend 0 k u a z = (z-u)^k*coreFactor u a z := by
  simp only [amend,mono,jet,kernel,pow_zero,ofReal_one,one_mul,coreFactor,pow_succ]
  ring

namespace Request
variable (Q : β → Request ι d) (y w : ι → ℝ) (x : β × ℂ)
omit [Fintype ι] in
lemma path_shift (z : ℂ) :
    (sweep Q (lift w) x).path y 1 0 z = (Q x.1).path y 1 0 z +
      amend 0 (d+1) (Q x.1).place.re (weights (d+1) ((Q x.1).place.im,x.2)) z • lift w := by
  funext i
  let A := (Q x.1).scalar y 1 i
  let V := (sweep Q (lift w) x).scalar y 1 i
  have he : V.toData = A.toData := rfl
  have hc : V.change = A.change + w i • weights (d+1) (A.height,x.2) := by
    rw [Adjusted.change,he,show V.height = A.height from rfl,show V.target=A.target+x.2*w i from rfl,
      add_sub_right_comm,weights_shift]
    rfl
  change V.line 0 z = A.line 0 z + amend 0 (d+1) A.center (weights (d+1) (A.height,x.2)) z * w i
  rw [Adjusted.line,Pi.add_apply,hc,he,amend_shift,Adjusted.line,Pi.add_apply,add_assoc]

end Request
end Hilbert16.Flags.Gaussian

