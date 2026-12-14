module

public import Hilbert16.Flags.FormalTaylor

@[expose] public section

/-!
# Inversion and signed normalization, equation (8.8)

A coefficient germ is required to be a unit at the leading
exponent. A nonzero coefficient germ alone is insufficient.
-/

noncomputable section
namespace Hilbert16.Flags.Series
variable {n : ℕ} {R : Type*} [CommRing R]

def monomialUnit (a : Exponent n) (u : Rˣ) : (Series n R)ˣ where
  val := single a (u : R)
  inv := single (-a) (↑u⁻¹ : R)
  val_inv := by simp [single_mul_single]
  inv_val := by simp [single_mul_single]

theorem positive_defect {x : Series n R} {ν : Exponent n} (u : Rˣ)
    (hc : x.coeff ν = u) (h : ∀ b, b < ν → x.coeff b = 0) :
    (1 - single (-ν) (↑u⁻¹ : R) * x).Positive := by
  intro a ha
  rw [coeff_sub,coeff_single_mul,sub_neg_eq_add,← single_zero_one,coeff_single]
  rcases ha.eq_or_lt with rfl | hlt
  · simp [hc]
  · rw [ite_eq_right hlt.ne,h _ (add_lt_of_neg_left _ hlt), mul_zero, sub_zero]

def inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : Series n R :=
  single (-ν) (↑u⁻¹ : R) * geometric (positive_defect u hc h)

theorem mul_inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : x * inverse x ν u hc h = 1 := by
  have H := mul_geometric (positive_defect u hc h)
  rw [sub_sub_cancel] at H
  rw [inverse, ← mul_assoc, mul_comm x]
  exact H

def unit (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : (Series n R)ˣ :=
  Units.mkOfMulEqOne x (inverse x ν u hc h) (mul_inverse x ν u hc h)

theorem isUnit_of_leading {x : Series n R} {ν : Exponent n}
    (hu : IsUnit (x.coeff ν)) (h : ∀ b, b < ν → x.coeff b = 0) : IsUnit x :=
  ⟨unit x ν hu.unit hu.unit_spec.symm h,rfl⟩

theorem coeff_inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) (a : Exponent n) :
    (inverse x ν u hc h).coeff a =
      (↑u⁻¹ : R) * ∑ k ∈ degrees (positive_defect u hc h) (a+ν),
        ((1 - single (-ν) (↑u⁻¹ : R) * x)^k).coeff (a+ν) := by
  rw [inverse,coeff_single_mul,sub_neg_eq_add,coeff_geometric]

theorem nonnegative_inverse {x : Series n R} (u : Rˣ) (hc : x.coeff 0 = u)
    (h : x.Nonnegative) : (inverse x 0 u hc h).Nonnegative := by
  intro a ha
  change (single (-(0 : Exponent n)) (↑u⁻¹ : R) * geometric (positive_defect u hc h)).coeff a = 0
  rw [coeff_single_mul,sub_neg_eq_add,add_zero,geometric_nonnegative _ _ ha,mul_zero]

def normalize (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R) : Series n R :=
  (↑U⁻¹ : Series n R) * shift ν F

theorem normalize_exact (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R) :
    single ν 1 * (U : Series n R) * normalize ν U F = F := by
  rw [normalize,shift, ← mul_assoc, mul_assoc (single ν 1), Units.mul_inv, mul_one,
    ← mul_assoc,single_mul_single,add_neg_cancel,mul_one,single_zero_one,one_mul]

theorem coeff_normalize (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R)
    (β : Exponent n) :
    (normalize ν U F).coeff β = ∑ p ∈ pairs ↑U⁻¹ (shift ν F) β,
      (↑U⁻¹ : Series n R).coeff p.1 * F.coeff (ν+p.2) := by
  simp only [normalize,coeff_mul,coeff_shift]

theorem coeff_normalize_ordinary (ν : Exponent n) (u : Rˣ) (F : Series n R)
    (β : Exponent n) :
    (normalize ν (monomialUnit 0 u) F).coeff β = (↑u⁻¹ : R) * F.coeff (ν+β) := by
  change (single (-(0 : Exponent n)) (↑u⁻¹ : R) * shift ν F).coeff β = _
  rw [neg_zero,coeff_single_mul,sub_zero,coeff_shift]

theorem child_normalize (ν : Exponent (n+1)) (U : (Series (n+1) R)ˣ)
    (F : Series (n+1) R) (a : ℝ) :
    (normalize ν U F).child a =
      ∑ p ∈ childPairs ↑U⁻¹ (shift ν F) a,
        (↑U⁻¹ : Series (n+1) R).child p.1 * shift ν.tail (F.child (ν.head + p.2)) := by
  simp only [normalize,child_mul,child_shift]

end Hilbert16.Flags.Series
