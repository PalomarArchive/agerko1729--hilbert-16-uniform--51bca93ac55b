module

public import Hilbert16.Flags.Convolution

@[expose] public section

/-!
# The paired lateral array

Off the given depth the list-indexed coefficient is zero. This
allows the same child projection at every depth, as used in
`Expansion.Chart.Next`. Pairing keeps the union of the supports.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
namespace Exponent
variable {n : ℕ}

def toList (x : Exponent n) : List ℝ := List.ofFn (ofLex x)

@[simp] theorem length_toList (x : Exponent n) : x.toList.length = n := List.length_ofFn

theorem toList_injective : Function.Injective (toList (n := n)) :=
  fun _ _ h => congrArg toLex (List.ofFn_inj.mp h)

theorem exists_toList {l : List ℝ} (h : l.length = n) : ∃ x : Exponent n, x.toList = l :=
  h ▸ ⟨toLex l.get,List.ofFn_get l⟩

theorem toList_succ (x : Exponent (n+1)) : x.toList = head x :: (tail x).toList :=
  List.ofFn_succ

@[simp] theorem toList_cons (a : ℝ) (x : Exponent n) :
    (cons a x).toList = a :: x.toList := by simp [toList_succ]

end Exponent
open Exponent

namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

def array : {n : ℕ} → Series n R → List ℝ → R
  | 0, x, [] => x.coeff 0
  | _ + 1, x, a :: l => array (x.child a) l
  | _, _, _ => 0

theorem array_child (x : Series (n+1) R) (a : ℝ) (l : List ℝ) :
    (x.child a).array l = x.array (a :: l) := rfl

@[simp] theorem array_toList (x : Series n R) (e : Exponent n) :
    x.array e.toList = x.coeff e := by
  induction n with
  | zero =>
    have h : e = 0 := Subsingleton.elim _ _
    simp [toList,h,array]
  | succ n ih => rw [toList_succ, ← array_child, ih, coeff_child, cons_head_tail]

theorem array_zero_of_length_ne (x : Series n R) (l : List ℝ)
    (h : l.length ≠ n) : x.array l = 0 := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [array]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ih (x.child a) l (by simpa using h)

@[simp] theorem array_zero (l : List ℝ) : (0 : Series n R).array l = 0 := by
  by_cases h : l.length = n
  · obtain ⟨e,rfl⟩ := exists_toList h
    simp
  · exact array_zero_of_length_ne _ l h

theorem array_eq_zero_iff {x : Series n R} : (∀ l, x.array l = 0) ↔ x = 0 := by
  constructor
  · intro h
    exact ext fun e => by simpa using h e.toList
  · rintro rfl l
    exact array_zero l

def pair (x y : Series n R) : Series n (R × R) :=
  ofCoeff (fun a => (x.coeff a, y.coeff a)) ((x.tree.union y.tree).mono (by
    intro a ha
    by_cases hx : x.coeff a = 0
    · exact .inr (fun hy => ha (Prod.ext hx hy))
    · exact .inl hx))

@[simp] theorem coeff_pair (x y : Series n R) (a : Exponent n) :
    (pair x y).coeff a = (x.coeff a, y.coeff a) := rfl

@[simp] theorem child_pair (x y : Series (n+1) R) (a : ℝ) :
    (pair x y).child a = pair (x.child a) (y.child a) := ext fun _ => rfl

theorem support_pair (x y : Series n R) : (pair x y).support = x.support ∪ y.support := by
  ext e
  change (x.coeff e,y.coeff e) ≠ (0,0) ↔ x.coeff e ≠ 0 ∨ y.coeff e ≠ 0
  simp only [ne_eq,Prod.mk.injEq,not_and_or]

theorem children_pair (x y : Series (n+1) R) :
    (pair x y).children = x.children ∪ y.children := by
  simp [children,support_pair,image_union]

theorem array_pair (x y : Series n R) (l : List ℝ) :
    (pair x y).array l = (x.array l, y.array l) := by
  by_cases h : l.length = n
  · obtain ⟨e,rfl⟩ := exists_toList h
    simp
  · simp only [array_zero_of_length_ne _ _ h]; rfl

theorem pair_eq_zero_iff {x y : Series n R} : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← array_eq_zero_iff, ← array_eq_zero_iff (x := x), ← array_eq_zero_iff (x := y)]
  simp only [array_pair,Prod.mk_eq_zero,forall_and]

theorem shift_pair (ν : Exponent n) (x y : Series n R) :
    shift ν (pair x y) = pair (shift ν x) (shift ν y) := ext fun _ => by simp

theorem nonnegative_pair {x y : Series n R} :
    (pair x y).Nonnegative ↔ x.Nonnegative ∧ y.Nonnegative := by
  simp only [Nonnegative,coeff_pair,Prod.mk_eq_zero,forall_and]

end Series
end Hilbert16.Flags
