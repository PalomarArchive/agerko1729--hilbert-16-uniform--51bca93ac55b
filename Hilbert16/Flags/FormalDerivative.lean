module

public import Hilbert16.Flags.GermJets

@[expose] public section

/-!
# Differentiating coefficient arrays

Differentiate the ordinary coefficient and the exponential
monomial separately. The derivative of each scale is allowed to
be an array. These arrays act by finite convolutions, including
the special case of finite signed shifts.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Series
variable {n : ℕ} {R : Type*} [CommRing R]

theorem coeff_mul_of_subset {x y u v : Series n R} (hx : x.support ⊆ u.support)
    (hy : y.support ⊆ v.support) (a : Exponent n) :
    (x*y).coeff a = ∑ p ∈ pairs u v a, x.coeff p.1 * y.coeff p.2 := by
  rw [coeff_mul]
  refine Finset.sum_subset (fun p hp => ?_) ?_
  · obtain ⟨h₁,h₂,he⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨hx h₁,hy h₂,he⟩
  · intro p hp hn
    by_cases h : x.coeff p.1 = 0
    · simp [h]
    · have h' : y.coeff p.2 = 0 := by
        by_contra he
        exact hn (mem_pairs.mpr ⟨h,he,(mem_pairs.mp hp).2.2⟩)
      simp [h']

def diagonal (d : Exponent n → R →+ R) (x : Series n R) : Series n R :=
  ofCoeff (fun a => d a (x.coeff a)) (x.tree.mono fun a ha he => ha (by simp [he]))

@[simp] theorem coeff_diagonal (d : Exponent n → R →+ R) (x : Series n R) (a : Exponent n) :
    (diagonal d x).coeff a = d a (x.coeff a) := rfl

theorem support_diagonal (d : Exponent n → R →+ R) (x : Series n R) :
    (diagonal d x).support ⊆ x.support := fun a ha he => ha (by simp [he])

@[simp] theorem diagonal_zero (d : Exponent n → R →+ R) : diagonal d 0 = 0 :=
  ext fun _ => by simp

theorem diagonal_add (d : Exponent n → R →+ R) (x y : Series n R) :
    diagonal d (x+y) = diagonal d x + diagonal d y := ext fun _ => by simp

theorem diagonal_single (d : Exponent n → R →+ R) (a : Exponent n) (r : R) :
    diagonal d (single a r) = single a (d a r) :=
  ext fun b => by by_cases h : b = a <;> simp [h]

theorem child_diagonal (d : Exponent (n+1) → R →+ R) (x : Series (n+1) R) (a : ℝ) :
    (diagonal d x).child a = diagonal (fun b => d (Exponent.cons a b)) (x.child a) :=
  ext fun _ => rfl

theorem diagonal_mul (d : Exponent n → R →+ R)
    (hd : ∀ a b c e, d (a+b) (c*e) = d a c * e + c * d b e) (x y : Series n R) :
    diagonal d (x*y) = diagonal d x * y + x * diagonal d y := by
  apply ext
  intro a
  rw [coeff_diagonal,coeff_mul,map_sum,coeff_add,
    coeff_mul_of_subset (support_diagonal d x) (Subset.refl _) a,
    coeff_mul_of_subset (Subset.refl _) (support_diagonal d y) a, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_diagonal,coeff_diagonal,← (mem_pairs.mp hp).2.2,hd]

def weight (m : Exponent n →+ R) (a : Exponent n) : R →+ R where
  toFun r := m a * r
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

theorem weight_mul (m : Exponent n →+ R) (x y : Series n R) :
    diagonal (weight m) (x*y) = diagonal (weight m) x * y + x * diagonal (weight m) y := by
  apply diagonal_mul
  intro a b c e
  change m (a+b) * (c*e) = (m a * c) * e + c * (m b * e)
  rw [map_add,add_mul,mul_assoc,mul_left_comm (m b)]

variable {ι : Type*} [Fintype ι] (d : R →+ R)
  (m : ι → Exponent n →+ R) (A : ι → Series n R)

/-- Each weight returns the negative of the corresponding
exponent. Each multiplier is the derivative of that scale. -/
def differentiate (x : Series n R) : Series n R :=
  diagonal (fun _ => d) x + ∑ j, A j * diagonal (weight (m j)) x

theorem coeff_differentiate (x : Series n R) (a : Exponent n) :
    (differentiate d m A x).coeff a = d (x.coeff a) +
      ∑ j, ∑ p ∈ pairs (A j) x a, (A j).coeff p.1 * (m j p.2 * x.coeff p.2) := by
  rw [differentiate,coeff_add,coeff_diagonal,coeff_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_mul_of_subset (Subset.refl _) (support_diagonal (weight (m j)) x) a]
  rfl

theorem differentiate_add (x y : Series n R) :
    differentiate d m A (x+y) = differentiate d m A x + differentiate d m A y := by
  simp only [differentiate,diagonal_add,mul_add,Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem differentiate_mul (hd : ∀ c e, d (c*e) = d c * e + c * d e) (x y : Series n R) :
    differentiate d m A (x*y) = differentiate d m A x * y + x * differentiate d m A y := by
  have hh (j : ι) : A j * diagonal (weight (m j)) (x*y) =
      (A j * diagonal (weight (m j)) x) * y + x * (A j * diagonal (weight (m j)) y) := by
    rw [weight_mul,mul_add,← mul_assoc,mul_left_comm (A j) x]
  simp only [differentiate,diagonal_mul (fun _ : Exponent n => d) (fun _ _ => hd),
    hh,Finset.sum_add_distrib,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  exact add_add_add_comm _ _ _ _

theorem differentiate_single (a : Exponent n) (r : R) :
    differentiate d m A (single a r) =
      single a (d r) + ∑ j, A j * single a (m j a * r) := by
  simp only [differentiate,diagonal_single]
  rfl

theorem differentiate_shifts (ν : ι → Exponent n) (c : ι → R) (x : Series n R)
    (a : Exponent n) :
    (differentiate d m (fun j => single (ν j) (c j)) x).coeff a =
      d (x.coeff a) + ∑ j, c j * (m j (a-ν j) * x.coeff (a-ν j)) := by
  simp only [differentiate,coeff_add,coeff_diagonal,coeff_sum,coeff_single_mul]
  rfl

end Hilbert16.Flags.Series
