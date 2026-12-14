module

public import Hilbert16.Interior.BinFrame

@[expose] public section

/-!
# A polynomial equation for a moving center in a pole-free box

Subtract the value of the rational function at the
prospective center before clearing its denominator.
The penultimate translated coefficient is polynomial in
the center. The unknown center speed only changes the
constant part of the field.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def cap (a b : Coeff m) (y : ℂ) := poly b y • shift a y - poly a y • shift b y

theorem shift_zero (a : Coeff m) (y : ℂ) : shift a y 0 = poly a y := by simp [shift,poly]

theorem cap_zero (a b : Coeff m) (y : ℂ) : cap a b y 0 = 0 := by simp [cap,shift_zero,mul_comm]

theorem cap_eval (a b : Coeff m) (y z : ℂ) :
    poly (cap a b y) z = poly b y*poly a (y+z)-poly a y*poly b (y+z) := by
  rw [cap,eval_sub,eval_smul,eval_smul,poly_shift,poly_shift]

theorem cap_equation (a b : Coeff m) (y z d : ℂ) (h₁ : poly b y ≠ 0) (h₂ : poly b (y+z) ≠ 0) :
    poly a (y+z) / poly b (y+z) - d =
      (poly a y / poly b y - d) + poly (cap a b y) z / (poly b y * poly b (y+z)) := by
  rw [cap_eval]
  field_simp
  ring

def capIndex (i j k : Fin (m+1)) : Fin (m+m+1) := ⟨i.val+(j.val-k.val),by omega⟩

def cross (a b : Coeff m) (k : Fin (m+1)) (l : Fin (m+m+1)) :=
  ∑ i, ∑ j, if l = capIndex i j k then a i*b j*j.val.choose k.val else 0

def capPoly (a b : Coeff m) (k : Fin (m+1)) : Coeff (m+m) := cross b a k-cross a b k

theorem cross_eval (a b : Coeff m) (k : Fin (m+1)) (t : ℂ) :
    poly (cross a b k) t = poly a t * shift b t k := by
  simp only [poly,shift,cross,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]
  rw [show (capIndex i j k).val = i.val+(j.val-k.val) from rfl,pow_add]
  ring

theorem capPoly_eval (a b : Coeff m) (k : Fin (m+1)) (t : ℂ) :
    poly (capPoly a b k) t = cap a b t k := by
  rw [capPoly,eval_sub,cross_eval,cross_eval]
  rfl

private theorem binomial_rate (i j : ℕ) :
    i.choose j * (i-j) = i.choose (j+1)*(j+1) := by
  cases i with
  | zero => simp
  | succ i => rw [← Nat.choose_mul_succ_eq,mul_comm,Nat.add_one_mul_choose_eq]

theorem shift_rate (a : Coeff m) (j : Fin m) (t : ℂ) :
    HasDerivAt (fun y => shift a y j.castSucc) ((j.succ.val:ℂ)*shift a t j.succ) t := by
  simp only [shift,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have he : (i.val.choose j.val:ℂ)*(↑(i.val-j.val):ℂ) =
      (i.val.choose j.succ.val:ℂ)*(j.succ.val:ℂ) := by exact_mod_cast binomial_rate i.val j.val
  have hh := ((hasDerivAt_id t).pow (i.val-j.val)).const_mul (a i*(i.val.choose j.val:ℂ))
  have hn : (j.succ.val:ℂ)*(a i*(i.val.choose j.succ.val:ℂ)*t^(i.val-j.succ.val)) =
      (a i*(i.val.choose j.val:ℂ))*((↑(i.val-j.val):ℂ)*t^(i.val-j.val-1)*1) := by
    rw [show i.val-j.val-1 = i.val-j.succ.val by simp [Nat.sub_sub]]
    linear_combination -a i*t^(i.val-j.succ.val)*he
  rw [hn]
  exact hh

theorem cap_simple (a b : Coeff m) (j : Fin m) (t : ℂ) (ha : poly a t = 0)
    (ha' : deriv (poly a) t = 0) (hb : poly b t ≠ 0)
    (h₀ : shift a t j.castSucc = 0) (h₁ : shift a t j.succ ≠ 0) :
    poly (capPoly a b j.castSucc) t = 0 ∧ deriv (poly (capPoly a b j.castSucc)) t ≠ 0 := by
  have hn : (j.succ.val:ℂ) ≠ 0 := by exact_mod_cast (show j.succ.val ≠ 0 by simp)
  have hd := (((at_poly b _).differentiableAt.hasDerivAt.mul (shift_rate a j t)).sub
    ((at_poly a _).differentiableAt.hasDerivAt.mul (shift_rate b j t))).deriv
  have he := funext (capPoly_eval a b j.castSucc)
  rw [he]
  change cap a b t j.castSucc = 0 ∧ deriv (poly b * (fun y => shift a y j.castSucc) -
      poly a * (fun y => shift b y j.castSucc)) t ≠ 0
  rw [hd]
  simp [cap,h₀,ha,ha',hb,h₁]
  simpa using hn

end Hilbert16.Interior.Scalar
