module

public import Hilbert16.Flags.Spectrum
public import Mathlib.Analysis.RCLike.Basic

@[expose] public section

/-!
# Convergent expressions in finitely many small monomials

At a prescribed exponent there are finitely many words. To
estimate the entire tail beyond an exponent, use Higman's lemma
to find finitely many subwords witnessing the strict inequality.
This uniform estimate does not require the positive exponents
to be bounded below in their *first* coordinate.
-/

noncomputable section
open Set Filter Function Topology
open scoped Pointwise
namespace Hilbert16.Flags.Generated
variable {I P : Type*} [Finite I] [Finite P] {n : ℕ}

theorem finite_subwords (A : Set (List I)) :
    ∃ W : Finset (List I), ∀ w ∈ A, ∃ v ∈ W, v ∈ A ∧ v.Sublist w := by
  classical
  by_contra! h
  choose f hf hn using h
  let W : ℕ → Finset (List I) := Nat.rec ∅ (fun _ s => insert (f s) s)
  have hm : Monotone W := monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _
  have hp := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (Eq (α := I)) (Set.finite_univ.partiallyWellOrderedOn (r := Eq))
  obtain ⟨i,j,hij,he⟩ := hp.exists_lt (f := fun i => f (W i)) (by simp)
  obtain ⟨v,hv,hp⟩ := List.sublistForall₂_iff.mp he
  rw [List.forall₂_eq_eq_eq] at hv
  subst v
  exact hn (W j) _ (hm (Nat.succ_le_of_lt hij) (Finset.mem_insert_self _ _)) (hf _) hp

structure Generators (n : ℕ) (P I : Type*) where
  shift : P → Exponent n
  step : I → Exponent n
  pos : ∀ i, 0 < step i

namespace Generators
variable (A : Generators n P I)

def advance (w : List I) : Exponent n := (w.map A.step).sum
def index (u : P × List I) := A.shift u.1 + A.advance u.2

def spectrum : Spectrum n :=
  Spectrum.generate (range A.step) (TreeSupport.of_finite (finite_range _))
    (by rintro _ ⟨i,rfl⟩; exact (A.pos i).le)

omit [Finite P] in
theorem permits (w : List I) : A.spectrum.permits w (A.advance w) := by
  induction w with
  | nil => exact A.spectrum.M.zero_mem
  | cons i w ih =>
    refine ⟨(A.step i,A.advance w),A.spectrum.mem_splits.mpr ⟨?_,
      A.spectrum.mem_of_permits ih,rfl⟩,A.pos i,ih⟩
    exact AddSubmonoid.subset_closure (mem_range_self i)

theorem tree : TreeSupport (range A.index) := by
  apply ((TreeSupport.of_finite (finite_range A.shift)).add A.spectrum.tree).mono
  rintro _ ⟨⟨j,w⟩,rfl⟩
  exact ⟨A.shift j,mem_range_self _,A.advance w,A.spectrum.mem_of_permits (A.permits w),rfl⟩

theorem finite_at (a : Exponent n) : {u | A.index u = a}.Finite := by
  have ht : (⋃ j, (fun w : List I => (j,w)) ''
      {w | A.spectrum.permits w (a - A.shift j)}).Finite :=
    finite_iUnion fun j => (A.spectrum.finite_words _).image _
  apply ht.subset
  rintro ⟨j,w⟩ h
  have he : A.advance w = a - A.shift j := eq_sub_of_add_eq' h
  exact mem_iUnion.mpr ⟨j,w,he ▸ A.permits w,rfl⟩

def terms (a : Exponent n) : Finset (P × List I) := (A.finite_at a).toFinset

@[simp] theorem mem_terms {a : Exponent n} {u : P × List I} : u ∈ A.terms a ↔ A.index u = a :=
  Set.Finite.mem_toFinset _

variable {K α : Type*} [RCLike K] {l : Filter α} (χ : Multiplicative (Exponent n) →* (α → K))

omit [Finite I] [Finite P] in
theorem character_advance (w : List I) (z : α) :
    χ (.ofAdd (A.advance w)) z = (w.map (fun i => χ (.ofAdd (A.step i)) z)).prod := by
  induction w with
  | nil => simp [advance]
  | cons i w ih =>
    change χ (.ofAdd (A.step i) * .ofAdd (A.advance w)) z = _
    simp only [map_mul,Pi.mul_apply,ih,List.map_cons,List.prod_cons]

omit [Finite I] [Finite P] in
theorem advance_le {z : α} {r : ℝ} (hr : ∀ i, ‖χ (.ofAdd (A.step i)) z‖ ≤ r) (w : List I) :
    ‖χ (.ofAdd (A.advance w)) z‖ ≤ r^w.length := by
  induction w with
  | nil => simp [advance]
  | cons i w ih =>
    change ‖χ (.ofAdd (A.step i) * .ofAdd (A.advance w)) z‖ ≤ _
    rw [map_mul,Pi.mul_apply,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hr i) ih (norm_nonneg _) ((norm_nonneg _).trans (hr i))

/-- All strictly later words, including words of arbitrarily
large degree, admit the same geometric majorant. -/
theorem uniform_tail (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (a : Exponent n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in l, ∀ u, a < A.index u → ‖χ (.ofAdd (A.index u - a)) z‖ ≤ r^u.2.length := by
  have hstep : ∀ᶠ z in l, ∀ i, ‖χ (.ofAdd (A.step i)) z‖ ≤ r :=
    eventually_all.mpr fun i => (tendsto_zero_iff_norm_tendsto_zero.mp (hχ _ (A.pos i))).eventually
      (eventually_le_nhds hr)
  suffices H : ∀ᶠ z in l, ∀ j w, a < A.index (j,w) →
      ‖χ (.ofAdd (A.index (j,w)-a)) z‖ ≤ r^w.length from
    H.mono fun z hz u => hz u.1 u.2
  apply eventually_all.mpr
  intro j
  obtain ⟨W,hW⟩ := finite_subwords {w | a < A.index (j,w)}
  have ht : ∀ᶠ z in l, ∀ w ∈ W, a < A.index (j,w) →
      ‖χ (.ofAdd (A.index (j,w)-a)) z‖ ≤ r^w.length := by
    apply (eventually_all_finset W).mpr
    intro w hw
    by_cases h : a < A.index (j,w)
    · exact ((tendsto_zero_iff_norm_tendsto_zero.mp (hχ _ (sub_pos.mpr h))).eventually
        (eventually_le_nhds (pow_pos hr _))).mono (fun _ he _ => he)
    · exact Eventually.of_forall fun _ hf => (h hf).elim
  filter_upwards [hstep,ht] with z hz ht w hw
  obtain ⟨v,hv,ha,hsub⟩ := hW w hw
  obtain ⟨t,hperm⟩ := hsub.exists_perm_append
  have he : A.advance w = A.advance v + A.advance t := by
    simpa [advance] using (hperm.map A.step).sum_eq
  have hi : A.index (j,w)-a = A.index (j,v)-a + A.advance t := by
    dsimp [index]; rw [he]; abel
  rw [hi,hperm.length_eq,List.length_append,pow_add]
  change ‖χ (.ofAdd (A.index (j,v)-a) * .ofAdd (A.advance t)) z‖ ≤ _
  rw [map_mul,Pi.mul_apply,norm_mul]
  exact mul_le_mul (ht v hv ha) (A.advance_le χ hz t) (norm_nonneg _) (pow_nonneg hr.le _)

end Generators
end Hilbert16.Flags.Generated
