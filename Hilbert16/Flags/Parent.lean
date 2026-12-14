module

public import Hilbert16.Flags.Jacobian

@[expose] public section

/-!
# The current exponent and the coefficient on the following band

The map to series in a single real rate, with coefficients in a
ring of arrays of lower depth, is a ring equivalence. In particular
the formal solve at a frozen current rate gives an actual array.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
namespace Exponent

def rate (a : ℝ) : Exponent 1 := cons a 0

@[simp] theorem head_rate (a : ℝ) : head (rate a) = a := rfl

@[simp] theorem rate_head (a : Exponent 1) : rate (head a) = a :=
  inj rfl (Subsingleton.elim _ _)

@[simp] theorem rate_zero : rate 0 = 0 := cons_zero

theorem rate_add (a b : ℝ) : rate (a+b) = rate a + rate b := inj rfl (Subsingleton.elim _ _)

theorem rate_lt_rate {a b : ℝ} : rate a < rate b ↔ a < b := by
  constructor
  · intro h
    exact (cons_lt_cons.mp h).elim id fun hh => (lt_irrefl _ hh.2).elim
  · exact fun h => cons_lt_cons.mpr (.inl h)

theorem head_lt_head {a b : Exponent 1} : head a < head b ↔ a < b := by
  simpa using (rate_lt_rate (a := head a) (b := head b)).symm

theorem rate_injective : Function.Injective rate := fun _ _ h => congrArg head h

end Exponent
open Exponent

namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

def outer (x : Series (n+1) R) : Series 1 (Series n R) :=
  ofCoeff (fun a => x.child (head a)) (by
    refine ⟨x.leftFinite_child.mono ?_,fun _ => trivial⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ha)

@[simp] theorem coeff_outer (x : Series (n+1) R) (a : Exponent 1) :
    x.outer.coeff a = x.child (head a) := rfl

def flatten (x : Series 1 (Series n R)) : Series (n+1) R :=
  assemble (fun a => x.coeff (rate a)) (x.leftFinite.mono (fun a ha => ⟨rate a,ha,rfl⟩))

@[simp] theorem child_flatten (x : Series 1 (Series n R)) (a : ℝ) :
    x.flatten.child a = x.coeff (rate a) := child_assemble _ _ _

@[simp] theorem flatten_outer (x : Series (n+1) R) : x.outer.flatten = x :=
  child_ext fun _ => by simp

@[simp] theorem outer_flatten (x : Series 1 (Series n R)) : x.flatten.outer = x :=
  ext fun _ => by simp

theorem outer_mul (x y : Series (n+1) R) : (x*y).outer = x.outer * y.outer := by
  apply ext
  intro a
  rw [coeff_outer,child_mul,coeff_mul]
  refine Finset.sum_bij' (fun p _ => (rate p.1,rate p.2))
    (fun p _ => (head p.1,head p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,he⟩ := mem_childPairs.mp hp
    exact mem_pairs.mpr ⟨mem_children.mp h₁,mem_children.mp h₂,by simp [← rate_add,he]⟩
  · intro p hp
    obtain ⟨h₁,h₂,he⟩ := mem_pairs.mp hp
    exact mem_childPairs.mpr ⟨mem_children.mpr h₁,mem_children.mpr h₂,congrArg head he⟩
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl

def parentEquiv (n : ℕ) (R : Type*) [CommRing R] :
    Series (n+1) R ≃+* Series 1 (Series n R) where
  toFun := outer
  invFun := flatten
  left_inv := flatten_outer
  right_inv := outer_flatten
  map_add' _ _ := ext fun _ => child_add _ _ _
  map_mul' := outer_mul

theorem outer_positive_iff (x : Series (n+1) R) :
    x.outer.Positive ↔ ∀ a ≤ 0, x.child a = 0 := by
  constructor
  · intro h a ha
    refine h (rate a) (le_of_not_gt fun hh => ?_)
    exact ha.not_gt (head_lt_head.mpr hh)
  · intro h a ha
    refine h (head a) (le_of_not_gt fun hh => ?_)
    exact ha.not_gt (head_lt_head.mp hh)

end Series

namespace Spectrum
variable {n : ℕ} {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Corrections to the current rate have *strictly positive first
exponent*. At each such exponent, lower rates can have arbitrary
signed exponents. -/
theorem existsUnique_frozen (S : Spectrum 1) (J : Matrix I I (Series n R))
    (B : I → List I → Series 1 (Series n R)) (hJ : IsUnit J.det) (h : S.Regular B) :
    ∃! X : I → Series (n+1) R, (∀ i, S.Increment (X i).outer) ∧
      S.Equation J B (fun i => (X i).outer) := by
  obtain ⟨Y,hY,hu⟩ := S.existsUnique_implicitRoot J B hJ h
  refine ⟨fun i => (Y i).flatten,by simpa using hY,?_⟩
  intro X hX
  have he := hu (fun i => (X i).outer) hX
  funext i
  simpa using congrArg Series.flatten (congrFun he i)

end Spectrum
end Hilbert16.Flags
