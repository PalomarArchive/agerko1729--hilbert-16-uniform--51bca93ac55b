module

public import Hilbert16.Interior.RootPatches
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Translating and dilating a bounded-degree scalar polynomial -/

noncomputable section
open Set Function
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def shift (a : Coeff m) (c : ℂ) : Coeff m :=
  fun j => ∑ i, a i*(i.val.choose j.val:ℂ)*c^(i.val-j.val)

def dilate (a : Coeff m) (s : ℂ) : Coeff m := fun i => a i*s^i.val

def unit (a : Coeff m) : Coeff m := (‖a‖:ℂ)⁻¹ • a

private theorem binomial (a t : ℂ) (n : Fin (m+1)) :
    ∑ i : Fin (m+1), (n.val.choose i.val:ℂ)*a^(n.val-i.val)*t^i.val = (a+t)^n.val := by
  let f := fun i => (n.val.choose i:ℂ)*a^(n.val-i)*t^i
  change (∑ i : Fin (m+1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,add_comm a,add_pow]
  have he : ∑ i ∈ Finset.range (m+1), f i = ∑ i ∈ Finset.range (n.val+1), f i := by
    symm
    refine Finset.sum_subset (Finset.range_mono n.isLt) ?_
    intro i _ hi
    have h : n.val < i := by simpa using hi
    simp [f,Nat.choose_eq_zero_of_lt h]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => by unfold f; ring

theorem poly_shift (a : Coeff m) (c z : ℂ) : poly (shift a c) z = poly a (c+z) := by
  simp only [poly,shift,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← binomial c z i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem poly_dilate (a : Coeff m) (s z : ℂ) : poly (dilate a s) z = poly a (s*z) := by
  simp only [poly,dilate,mul_pow,mul_assoc]

theorem poly_unit (a : Coeff m) (z : ℂ) : poly (unit a) z = (‖a‖:ℂ)⁻¹ * poly a z := by
  simp [poly,unit,Finset.mul_sum,mul_assoc]

theorem unit_norm {a : Coeff m} (ha : a ≠ 0) : ‖unit a‖ = 1 := by simp [unit,norm_smul,ha]

theorem shift_nonzero {a : Coeff m} (ha : a ≠ 0) (c : ℂ) : shift a c ≠ 0 := by
  intro he
  have hh : poly a = 0 := by
    funext z
    have h := poly_shift a c (z-c)
    rw [he] at h
    simpa [poly] using h.symm
  obtain ⟨j,_,hj⟩ := high ha 0
  simp [hh] at hj

theorem dilate_nonzero {a : Coeff m} (ha : a ≠ 0) {s : ℂ} (hs : s ≠ 0) : dilate a s ≠ 0 := by
  intro he
  apply ha
  funext i
  have h := congrFun he i
  simpa [dilate,hs] using h

def framed (a : Coeff m) (c s : ℂ) := unit (dilate (shift a c) s)

theorem framed_eq (a : Coeff m) (c s z : ℂ) :
    poly (framed a c s) z = (‖dilate (shift a c) s‖:ℂ)⁻¹ * poly a (c+s*z) := by
  rw [framed,poly_unit,poly_dilate,poly_shift]

theorem framed_deriv (a : Coeff m) (c s z : ℂ) :
    deriv (poly (framed a c s)) z =
      (‖dilate (shift a c) s‖:ℂ)⁻¹ * (deriv (poly a) (c+s*z)*s) := by
  rw [funext (framed_eq a c s)]
  have ht : HasDerivAt (fun t => c+s*t) s z := by simpa using ((hasDerivAt_id z).const_mul s).const_add c
  exact (((at_poly a _).differentiableAt.hasDerivAt.comp z ht).const_mul _).deriv

end Hilbert16.Interior.Scalar
