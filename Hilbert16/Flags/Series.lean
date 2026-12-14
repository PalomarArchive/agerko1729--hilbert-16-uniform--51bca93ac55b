module

public import Hilbert16.Flags.Increments

@[expose] public section

/-!
# The ring of flag coefficient arrays

Coefficients may themselves be germs. The operations are formal
and require no convergence of an array on the real ray.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent

def seriesRing (n : ℕ) (R : Type*) [CommRing R] : Subring (HahnSeries (Exponent n) R) where
  carrier := {x | TreeSupport x.support}
  zero_mem' := by
    change TreeSupport (0 : HahnSeries (Exponent n) R).support
    rw [HahnSeries.support_zero]
    exact TreeSupport.of_finite finite_empty
  one_mem' := by
    change TreeSupport (1 : HahnSeries (Exponent n) R).support
    rw [← HahnSeries.single_zero_one]
    exact (TreeSupport.of_finite (finite_singleton 0)).mono HahnSeries.support_single_subset
  add_mem' {x y} hx hy := (TreeSupport.union hx hy).mono (HahnSeries.support_add_subset x y)
  neg_mem' {x} hx := TreeSupport.mono hx (HahnSeries.support_neg_subset x)
  mul_mem' {x y} hx hy := (TreeSupport.add hx hy).mono HahnSeries.support_mul_subset

abbrev Series (n : ℕ) (R : Type*) [CommRing R] := ↥(seriesRing n R)

namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

def coeff (x : Series n R) : Exponent n → R := x.val.coeff
def support (x : Series n R) : Set (Exponent n) := Function.support x.coeff
theorem tree (x : Series n R) : TreeSupport x.support := x.property

def ofCoeff (f : Exponent n → R) (hf : TreeSupport (Function.support f)) : Series n R :=
  ⟨⟨f, hf.isPWO⟩, hf⟩

@[simp] theorem coeff_ofCoeff (f : Exponent n → R) (hf) : (ofCoeff f hf).coeff = f := rfl

@[ext] theorem ext {x y : Series n R} (h : ∀ a, x.coeff a = y.coeff a) : x = y :=
  Subtype.ext (HahnSeries.coeff_injective (funext h))

@[simp] theorem coeff_zero (a : Exponent n) : (0 : Series n R).coeff a = 0 := rfl
@[simp] theorem coeff_add (x y : Series n R) (a : Exponent n) :
    (x+y).coeff a = x.coeff a + y.coeff a := rfl
@[simp] theorem coeff_neg (x : Series n R) (a : Exponent n) : (-x).coeff a = -x.coeff a := rfl
@[simp] theorem coeff_sub (x y : Series n R) (a : Exponent n) :
    (x-y).coeff a = x.coeff a - y.coeff a := by simp [sub_eq_add_neg]

theorem coeff_sum {ι : Type*} (I : Finset ι) (x : ι → Series n R) (a : Exponent n) :
    (∑ i ∈ I, x i).coeff a = ∑ i ∈ I, (x i).coeff a := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih => simp [hi, ih]

def pairs (x y : Series n R) (a : Exponent n) : Finset (Exponent n × Exponent n) :=
  Finset.antidiagonal x.tree.isPWO y.tree.isPWO a

theorem mem_pairs {x y : Series n R} {a : Exponent n} {p : Exponent n × Exponent n} :
    p ∈ pairs x y a ↔ x.coeff p.1 ≠ 0 ∧ y.coeff p.2 ≠ 0 ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal

theorem coeff_mul (x y : Series n R) (a : Exponent n) :
    (x*y).coeff a = ∑ p ∈ pairs x y a, x.coeff p.1 * y.coeff p.2 :=
  HahnSeries.coeff_mul

def single (a : Exponent n) (r : R) : Series n R :=
  ⟨HahnSeries.single a r,
    (TreeSupport.of_finite (finite_singleton a)).mono HahnSeries.support_single_subset⟩

@[simp] theorem coeff_single (a b : Exponent n) (r : R) :
    (single a r).coeff b = if b = a then r else 0 := by
  change (HahnSeries.single a r).coeff b = _
  rw [HahnSeries.coeff_single]
  split <;> simp_all

@[simp] theorem single_zero_one : single (0 : Exponent n) (1 : R) = 1 :=
  Subtype.ext HahnSeries.single_zero_one

theorem single_mul_single (a b : Exponent n) (r s : R) :
    single a r * single b s = single (a+b) (r*s) :=
  Subtype.ext HahnSeries.single_mul_single

theorem coeff_single_mul (a b : Exponent n) (r : R) (x : Series n R) :
    (single a r * x).coeff b = r * x.coeff (b-a) := HahnSeries.coeff_single_mul

/-- Division by the flag monomial at ν. The sign of ν is unrestricted. -/
def shift (ν : Exponent n) (x : Series n R) : Series n R := single (-ν) 1 * x

@[simp] theorem coeff_shift (ν : Exponent n) (x : Series n R) (a : Exponent n) :
    (shift ν x).coeff a = x.coeff (ν+a) := by
  simp [shift,coeff_single_mul,add_comm]

@[simp] theorem shift_zero (x : Series n R) : shift 0 x = x := ext fun _ => by simp

theorem shift_shift (ν μ : Exponent n) (x : Series n R) :
    shift ν (shift μ x) = shift (μ+ν) x := ext fun _ => by simp [add_assoc]

def Nonnegative (x : Series n R) : Prop := ∀ a, a < 0 → x.coeff a = 0
def Positive (x : Series n R) : Prop := ∀ a, a ≤ 0 → x.coeff a = 0

theorem exists_leading {x : Series n R} (hx : x ≠ 0) :
    ∃ a, x.coeff a ≠ 0 ∧ ∀ b, b < a → x.coeff b = 0 := by
  have hn : x.support.Nonempty := by
    by_contra! he
    apply hx
    apply ext
    intro b
    by_contra h
    have : b ∈ x.support := h
    rw [he] at this
    exact this
  obtain ⟨a,ha,hm⟩ := x.tree.exists_least hn
  exact ⟨a,ha,fun b hb => Classical.byContradiction fun hh => hb.not_ge (hm hh)⟩

theorem shift_nonnegative {x : Series n R} {ν : Exponent n}
    (h : ∀ b, b < ν → x.coeff b = 0) : (shift ν x).Nonnegative := by
  intro b hb
  rw [coeff_shift]
  exact h _ (add_lt_of_neg_right _ hb)

def child (x : Series (n+1) R) (a : ℝ) : Series n R :=
  ofCoeff (fun b => x.coeff (cons a b)) (x.tree.2 a)

def children (x : Series (n+1) R) : Set ℝ := head '' x.support

theorem leftFinite (x : Series (n+1) R) : LeftFinite x.children := x.tree.1

@[simp] theorem coeff_child (x : Series (n+1) R) (a : ℝ) (b : Exponent n) :
    (x.child a).coeff b = x.coeff (cons a b) := rfl

theorem mem_children {x : Series (n+1) R} {a : ℝ} :
    a ∈ x.children ↔ x.child a ≠ 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩ he
    apply hu
    simpa using congrArg (fun y : Series n R => y.coeff (tail u)) he
  · intro h
    obtain ⟨b,hb,_⟩ := exists_leading h
    exact ⟨cons a b,hb,rfl⟩

theorem child_shift (ν : Exponent (n+1)) (x : Series (n+1) R) (a : ℝ) :
    (shift ν x).child a = shift (tail ν) (x.child (head ν + a)) := by
  apply ext
  intro b
  simp [cons_add]

theorem Nonnegative.negative_child {x : Series (n+1) R} (h : x.Nonnegative)
    {a : ℝ} (ha : a < 0) : x.child a = 0 := by
  apply ext
  intro b
  exact h _ (Exponent.lt_iff.mpr (.inl ha))

theorem Nonnegative.zero_child {x : Series (n+1) R} (h : x.Nonnegative) :
    (x.child 0).Nonnegative := by
  intro a ha
  exact h _ (by simpa using (cons_lt_cons.mpr (.inr ⟨rfl,ha⟩) : cons 0 a < cons 0 0))

end Series
end Hilbert16.Flags
