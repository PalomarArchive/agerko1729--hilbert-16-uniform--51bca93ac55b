module

public import Hilbert16.Transfer.Tree.Universal

@[expose] public section

/-! Finite sums of trees collect coefficients of equal
exponents before the corresponding zero tests. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

namespace Support
variable {I : Type*} (s : Finset I) (S : I → Support)

def unions : Support where
  set := ⋃ i ∈ s, (S i).set
  finite d := by
    simp only [iUnion_inter]
    exact s.finite_toSet.biUnion fun _ _ => (S _).finite d

@[simp] lemma mem_unions (t : ℝ) : t ∈ (unions s S).set ↔ ∃ i ∈ s, t ∈ (S i).set := by
  simp [unions]

lemma cut_subset {i : I} (hi : i ∈ s) (d) : (S i).cut d ⊆ (unions s S).cut d := by
  intro t ht
  obtain ⟨ht,hd⟩ := mem_cut.mp ht
  exact mem_cut.mpr ⟨(mem_unions _ _ _).mpr ⟨i,hi,ht⟩,hd⟩

end Support

namespace Tree

def values : Tree n Y 0 → Bool → Y → ℂ
  | .pair f => f

def value (D : Tree n Y 0) := D.values true

def support : Tree n Y (q+1) → Support
  | .step _ I _ => I

def next : Tree n Y (q+1) → ℝ → Tree n Y q
  | .step _ _ H => H

lemma pair_values (D : Tree n Y 0) : pair D.values = D := by cases D; rfl

lemma step_eta (D : Tree n Y (q+1)) : step D.root D.support D.next = D := by cases D; rfl

variable {I : Type*} (s : Finset I)

def sum : {q : ℕ} → (I → Tree n Y q) → Tree n Y q
  | 0, F => .pair (fun σ => ∑ i ∈ s,(F i).values σ)
  | _+1,F => .step (∑ i ∈ s,(F i).root) (Support.unions s fun i => (F i).support)
    (fun t => sum (fun i => (F i).next t))

lemma sum_root (F : I → Tree n Y q) : (sum s F).root = ∑ i ∈ s,(F i).root := by
  cases q with
  | zero =>
    funext x
    simp only [sum,root,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases F i; rfl
  | succ q => rfl

lemma sum_zero {F : I → Tree n Y q} (h : ∀ i ∈ s, F i = 0) : sum s F = 0 := by
  induction q with
  | zero =>
    unfold sum
    congr 1
    funext σ
    exact Finset.sum_eq_zero (fun i hi => by rw [h i hi]; rfl)
  | succ q ih =>
    rw [sum,zero_step]
    congr 1
    · exact Finset.sum_eq_zero fun i hi => by rw [h i hi,zero_root]
    · ext t
      rw [Support.mem_unions,Support.zero_set]
      simp only [mem_empty_iff_false,iff_false]
      rintro ⟨i,hi,he⟩
      rw [h _ hi] at he
      exact he
    exact funext fun t => ih (fun i hi => by rw [h i hi]; rfl)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {D : Tree n Y (q+1)}

lemma Legal.unroll (h : D.Legal J) : (∀ t ∉ D.support.set, D.next t = 0) ∧ ∀ t, (D.next t).Legal J := by
  cases D; exact h

lemma legal_sum {F : I → Tree n Y q} (h : ∀ i ∈ s, (F i).Legal J) : (sum s F).Legal J := by
  induction q with
  | zero =>
    refine fun σ y hy => Finset.analyticAt_sum _ fun i hi => ?_
    have ht := h i hi
    rw [← (F i).pair_values] at ht
    exact ht σ _ hy
  | succ q ih =>
    refine ⟨fun t ht => sum_zero _ (fun i hi => (h i hi).unroll.1 t ?_),fun t => ih fun i hi => (h i hi).unroll.2 t⟩
    exact fun he => ht ((Support.mem_unions _ _ _).mpr ⟨i,hi,he⟩)

end Tree
end Hilbert16.Transfer
