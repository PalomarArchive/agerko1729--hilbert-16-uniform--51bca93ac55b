module

public import Hilbert16.Interior.SceneProfiles
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Nonvanishing and simple zeros of the real limiting quotient -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar

variable {X : Type} {F : Ultrafilter X} {m : ℕ}

theorem real_limit {z : X → ℂ} {l : ℂ} (ht : Tendsto z F (𝓝 l))
    (hr : ∀ᶠ x in F, conj (z x) = z x) : conj l = l :=
  tendsto_nhds_unique ((Complex.continuous_conj.continuousAt.tendsto.comp ht).congr' hr) ht

theorem real_vector_limit {a : X → Coeff m} {n : Coeff m}
    (ht : Tendsto a F (𝓝 n)) (hr : ∀ᶠ x in F, RealVector (a x)) : RealVector n :=
  fun i => real_limit (tendsto_pi_nhds.mp ht i) (hr.mono fun _ h => h i)

theorem cast_re {a : ℂ} (ha : conj a = a) : (a.re:ℂ) = a := by
  refine Complex.ext rfl ?_
  have h := congrArg Complex.im ha
  simp only [Complex.conj_im] at h
  simp only [Complex.ofReal_im]
  linarith

theorem real_active {a : ℂ} (ha : conj a = a) (hn : a ≠ 0) : a.re ≠ 0 :=
  Complex.ofReal_ne_zero.mp (by rw [cast_re ha]; exact hn)

theorem real_derivative {f : ℂ → ℂ} {t : ℝ} {v : ℂ} (h : HasDerivAt f v (t:ℂ))
    (hr : ∀ t : ℝ, conj (f t) = f t) : (v.re:ℂ) = v := by
  have he := h.real_of_complex.ofReal_comp
  have hh : (fun s : ℝ => (↑(f s).re:ℂ)) = fun s : ℝ => f s := funext fun s => cast_re (hr s)
  rw [hh] at he
  exact he.unique h.comp_ofReal

def quotient (b : ℂ) (a d : Coeff m) (z : ℂ) := b * poly a z / poly d z

theorem quotient_simple {b : ℂ} {a d : Coeff m} {y : ℝ} (hb : conj b = b)
    (ha : RealVector a) (hd : RealVector d) (hn : b ≠ 0) (hv : poly d y ≠ 0)
    (hz : poly a y ≠ 0 ∨ deriv (poly a) y ≠ 0) :
    (quotient b a d y).re ≠ 0 ∨ deriv (fun z : ℝ => (quotient b a d z).re) y ≠ 0 := by
  have hr (t : ℝ) : conj (quotient b a d t) = quotient b a d t := by simp [quotient,hb,ha.eval,hd.eval]
  by_cases h : poly a y = 0
  swap
  · exact .inl (real_active (hr y) (div_ne_zero (mul_ne_zero hn h) hv))
  have he := ((at_poly a (y:ℂ)).differentiableAt.hasDerivAt.const_mul b).div
    (at_poly d (y:ℂ)).differentiableAt.hasDerivAt hv
  have hd' : HasDerivAt (quotient b a d) (b * deriv (poly a) y / poly d y) (y:ℂ) :=
    he.congr_deriv (by simp only [h,mul_zero,zero_mul,sub_zero]; field_simp)
  right
  rw [hd'.real_of_complex.deriv]
  refine Complex.ofReal_ne_zero.mp ?_
  rw [real_derivative hd' hr]
  exact div_ne_zero (mul_ne_zero hn (hz.resolve_left (not_not.mpr h))) hv

end Hilbert16.Interior.Scene

