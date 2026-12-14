module

public import Hilbert16.Flags.Series

@[expose] public section

/-!
# Coefficient operations at one parent

Calculating the children before taking the product gives exactly
the same array as extracting them after multiplication. At each
parent the sum is finite. This identity includes cancellations.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Series
open Exponent
variable {n : ℕ} {R : Type*} [CommRing R]

@[simp] theorem child_zero (a : ℝ) : (0 : Series (n+1) R).child a = 0 :=
  ext fun _ => rfl

@[simp] theorem child_add (x y : Series (n+1) R) (a : ℝ) :
    (x+y).child a = x.child a + y.child a :=
  ext fun _ => rfl

@[simp] theorem child_sub (x y : Series (n+1) R) (a : ℝ) :
    (x-y).child a = x.child a - y.child a :=
  ext fun _ => by simp

theorem child_sum {ι : Type*} (I : Finset ι) (x : ι → Series (n+1) R) (a : ℝ) :
    (∑ i ∈ I, x i).child a = ∑ i ∈ I, (x i).child a :=
  ext fun _ => by simp [coeff_sum]

def childPairs (x y : Series (n+1) R) (a : ℝ) : Finset (ℝ × ℝ) :=
  Finset.antidiagonal x.leftFinite.isWF.isPWO y.leftFinite.isWF.isPWO a

theorem mem_childPairs {x y : Series (n+1) R} {a : ℝ} {p : ℝ × ℝ} :
    p ∈ childPairs x y a ↔ p.1 ∈ x.children ∧ p.2 ∈ y.children ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal

theorem child_mul (x y : Series (n+1) R) (a : ℝ) :
    (x*y).child a = ∑ p ∈ childPairs x y a, x.child p.1 * y.child p.2 := by
  apply ext
  intro b
  simp only [coeff_child,coeff_mul,coeff_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ => ⟨(head p.1,head p.2),(tail p.1,tail p.2)⟩)
    (fun p _ => (cons p.1.1 p.2.1,cons p.1.2 p.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨v,w⟩ h
    obtain ⟨hv,hw,he⟩ := mem_pairs.mp h
    refine Finset.mem_sigma.mpr ⟨mem_childPairs.mpr ?_, mem_pairs.mpr ?_⟩
    · exact ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hw,congrArg head he⟩
    · exact ⟨by simpa using hv,by simpa using hw,by simpa using congrArg tail he⟩
  · rintro ⟨⟨v,w⟩,⟨u,z⟩⟩ h
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp h
    have he : v+w = a := (mem_childPairs.mp hp).2.2
    obtain ⟨hu,hz,hz'⟩ := mem_pairs.mp hq
    change u+z = b at hz'
    exact mem_pairs.mpr ⟨hu,hz,by simp [← cons_add,he,hz']⟩
  · rintro ⟨v,w⟩ _
    simp
  · rintro ⟨⟨v,w⟩,⟨u,z⟩⟩ _
    simp
  · intro p hp
    simp

def assemble (f : ℝ → Series n R) (hf : LeftFinite (Function.support f)) : Series (n+1) R :=
  ofCoeff (fun e => (f (head e)).coeff (tail e)) (by
    refine ⟨hf.mono ?_,fun a => (f a).tree.mono ?_⟩
    · rintro _ ⟨x,hx,rfl⟩ he
      apply hx
      simp [he]
    · intro b hb
      simpa [fiber, support] using hb)

@[simp] theorem child_assemble (f : ℝ → Series n R) (hf) (a : ℝ) :
    (assemble f hf).child a = f a := by
  apply ext
  intro b
  change (f (head (cons a b))).coeff (tail (cons a b)) = _
  simp

theorem child_ext {x y : Series (n+1) R} (h : ∀ a, x.child a = y.child a) : x = y := by
  apply ext
  intro e
  simpa using congrArg (fun v : Series n R => v.coeff (tail e)) (h (head e))

theorem leftFinite_child (x : Series (n+1) R) : LeftFinite (Function.support x.child) :=
  x.leftFinite.mono fun _ hx => mem_children.mpr hx

@[simp] theorem assemble_child (x : Series (n+1) R) : assemble x.child x.leftFinite_child = x :=
  child_ext fun _ => child_assemble _ _ _

/-- The normalization chosen separately at each child can change
the whole lower subtree. A nonzero child is never created from
a zero child. -/
def shiftChildren (x : Series (n+1) R) (ν : ℝ → Exponent n) : Series (n+1) R :=
  assemble (fun a => shift (ν a) (x.child a))
    (x.leftFinite_child.mono fun a h he => h (by simp [he,shift]))

@[simp] theorem child_shiftChildren (x : Series (n+1) R) (ν : ℝ → Exponent n) (a : ℝ) :
    (x.shiftChildren ν).child a = shift (ν a) (x.child a) :=
  child_assemble _ _ _

end Hilbert16.Flags.Series
