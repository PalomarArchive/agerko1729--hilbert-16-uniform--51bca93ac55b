module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Order.Fin.Tuple
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Trees of exponents (Definitions 4.29 and 4.36)

The first entry is the exponent of the fastest scale. A support
restriction is imposed separately at each prefix. There is no
uniform lower bound on the children of different parents.
-/

noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags

def LeftFinite (s : Set ℝ) : Prop := ∀ M : ℝ, (s ∩ Iic M).Finite

namespace LeftFinite
variable {s t : Set ℝ}

theorem mono (ht : LeftFinite t) (h : s ⊆ t) : LeftFinite s :=
  fun M => (ht M).subset (inter_subset_inter_left _ h)

theorem of_finite (h : s.Finite) : LeftFinite s :=
  fun _ => h.subset inter_subset_left

theorem union (hs : LeftFinite s) (ht : LeftFinite t) : LeftFinite (s ∪ t) := by
  intro M
  rw [union_inter_distrib_right]
  exact (hs M).union (ht M)

theorem isWF (hs : LeftFinite s) : s.IsWF := by
  rw [isWF_iff_no_descending_seq]
  intro f hf hm
  exact isWF_iff_no_descending_seq.mp (hs (f 0)).isWF f hf
    (fun n => ⟨hm n, hf.antitone (Nat.zero_le n)⟩)

theorem bddBelow (hs : LeftFinite s) : BddBelow s := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact bddBelow_empty
  · exact ⟨hs.isWF.min hn, fun _ hx => hs.isWF.min_le hn hx⟩

theorem add (hs : LeftFinite s) (ht : LeftFinite t) : LeftFinite (s + t) := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := ht.bddBelow
  intro M
  refine ((hs (M - b)).add (ht (M - a))).subset ?_
  rintro _ ⟨⟨x, hx, y, hy, rfl⟩, h⟩
  change x + y ≤ M at h
  exact ⟨x, ⟨hx, le_sub_iff_add_le.mpr ((add_le_add_right (hb hy) x).trans h)⟩,
    y, ⟨hy, by change y ≤ M - a; linarith [ha hx]⟩, rfl⟩

theorem gap (hs : LeftFinite s) : ∃ δ > 0, ∀ x ∈ s, 0 < x → δ ≤ x := by
  rcases (s ∩ Ioi 0).eq_empty_or_nonempty with he | hn
  · refine ⟨1, one_pos, fun x hx hp => ?_⟩
    have : x ∈ s ∩ Ioi 0 := ⟨hx,hp⟩
    rw [he] at this
    exact this.elim
  · have H := hs.isWF.mono (inter_subset_left : s ∩ Ioi 0 ⊆ s)
    exact ⟨H.min hn, (H.min_mem hn).2, fun _ hx hp => H.min_le hn ⟨hx,hp⟩⟩

end LeftFinite

abbrev Exponent (n : ℕ) := Lex (Fin n → ℝ)

namespace Exponent
variable {n : ℕ}

def cons (a : ℝ) (x : Exponent n) : Exponent (n + 1) := toLex (Fin.cons a (ofLex x))
def head (x : Exponent (n + 1)) : ℝ := ofLex x 0
def tail (x : Exponent (n + 1)) : Exponent n := toLex (Fin.tail (ofLex x))

@[simp] theorem head_cons (a : ℝ) (x : Exponent n) : head (cons a x) = a := rfl
@[simp] theorem tail_cons (a : ℝ) (x : Exponent n) : tail (cons a x) = x := by
  simp [cons, tail]

@[simp] theorem cons_head_tail (x : Exponent (n + 1)) : cons (head x) (tail x) = x :=
  congrArg toLex (Fin.cons_self_tail (ofLex x))

theorem inj {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) :
    x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]

theorem cons_lt_cons {a b : ℝ} {x y : Exponent n} :
    cons a x < cons b y ↔ a < b ∨ a = b ∧ x < y :=
  Fin.pi_lex_lt_cons_cons (α := fun _ => ℝ) (· < ·)

theorem lt_iff {x y : Exponent (n + 1)} :
    x < y ↔ head x < head y ∨ head x = head y ∧ tail x < tail y := by
  simpa using cons_lt_cons (a := head x) (b := head y) (x := tail x) (y := tail y)

@[simp] theorem head_zero : head (0 : Exponent (n + 1)) = 0 := rfl
@[simp] theorem tail_zero : tail (0 : Exponent (n + 1)) = 0 := rfl
@[simp] theorem head_add (x y : Exponent (n + 1)) : head (x+y) = head x + head y := rfl
@[simp] theorem tail_add (x y : Exponent (n + 1)) : tail (x+y) = tail x + tail y := rfl
@[simp] theorem cons_zero : cons 0 (0 : Exponent n) = 0 := cons_head_tail 0
theorem cons_add (a b : ℝ) (x y : Exponent n) :
    cons (a + b) (x + y) = cons a x + cons b y := inj (by simp) (by simp)

def fiber (s : Set (Exponent (n+1))) (a : ℝ) : Set (Exponent n) := cons a ⁻¹' s

theorem mem_fiber {s : Set (Exponent (n+1))} {x : Exponent (n+1)} (hx : x ∈ s) :
    tail x ∈ fiber s (head x) := by simpa [fiber] using hx

end Exponent

open Exponent

/-- Leaf supports with left-finite sets of children at every prefix. -/
def TreeSupport : {n : ℕ} → Set (Exponent n) → Prop
  | 0, _ => True
  | _ + 1, s => LeftFinite (head '' s) ∧ ∀ a, TreeSupport (fiber s a)

namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}

theorem mono (ht : TreeSupport t) (h : s ⊆ t) : TreeSupport s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ht.1.mono (image_mono h), fun a => ih (ht.2 a) (preimage_mono h)⟩

theorem of_finite (h : s.Finite) : TreeSupport s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨LeftFinite.of_finite (h.image head), fun a => ih ?_⟩
    exact (h.image tail).subset fun x hx => ⟨cons a x, hx, tail_cons a x⟩

theorem union (hs : TreeSupport s) (ht : TreeSupport t) : TreeSupport (s ∪ t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨by rw [image_union]; exact hs.1.union ht.1,
      fun a => ih (hs.2 a) (ht.2 a)⟩

theorem biUnion {ι : Type*} {I : Set ι} (hi : I.Finite) {f : ι → Set (Exponent n)}
    (hf : ∀ i ∈ I, TreeSupport (f i)) : TreeSupport (⋃ i ∈ I, f i) := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using of_finite (finite_empty : (∅ : Set (Exponent n)).Finite)
  | @insert a I ha hI ih =>
    rw [biUnion_insert]
    exact (hf a (mem_insert _ _)).union (ih fun i hi => hf i (mem_insert_of_mem _ hi))

theorem exists_least (hs : TreeSupport s) (hn : s.Nonempty) : ∃ x, IsLeast s x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun y _ => (Subsingleton.elim x y).le⟩
  | succ n ih =>
    have H := hs.1.isWF
    let a := H.min (hn.image head)
    obtain ⟨x,hx,he⟩ := H.min_mem (hn.image head)
    change head x = a at he
    have hx' : tail x ∈ fiber s a := he ▸ mem_fiber hx
    obtain ⟨y,hy,hmin⟩ := ih (hs.2 a) ⟨tail x,hx'⟩
    refine ⟨cons a y,hy,fun z hz => le_of_not_gt ?_⟩
    intro hh
    have h := Exponent.lt_iff.mp hh
    rw [head_cons, tail_cons] at h
    rcases h with hh | ⟨he,hh⟩
    · exact hh.not_ge (H.min_le _ (mem_image_of_mem _ hz))
    · exact hh.not_ge (hmin (he ▸ mem_fiber hz))

theorem isWF (hs : TreeSupport s) : s.IsWF := by
  refine (isWF_iff_no_descending_seq (s := s)).mpr ?_
  intro f hf hm
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (hs.mono (range_subset_iff.mpr hm)).exists_least (range_nonempty f)
  exact (hf (Nat.lt_succ_self i)).not_ge (hi (mem_range_self _))

theorem isPWO (hs : TreeSupport s) : s.IsPWO := hs.isWF.isPWO

end TreeSupport
end Hilbert16.Flags
