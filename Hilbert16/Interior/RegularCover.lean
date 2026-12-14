module

public import Hilbert16.Interior.RankIncrease

@[expose] public section

/-!
# Passing from regular cover estimates to arbitrary compact analytic loci

Induct on the remaining dimension in the unknown block.
A locally persistent equation can be handled on the regular
locus. At all other zeros an additional regular equation
from a fixed finite list increases the rank.
-/

noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.RegularCover
open TangentDirections

variable {P X : Type}

structure Cover (P X : Type) where
  good : (P → Set X) → Prop
  empty : good (fun _ => ∅)
  mono : ∀ {s t : P → Set X}, (∀ p, s p ⊆ t p) → good t → good s
  union : ∀ {s t : P → Set X}, good s → good t → good (fun p => s p ∪ t p)

variable (C : Cover P X)

theorem Cover.all {ι : Type} [Fintype ι] {s : ι → P → Set X} (h : ∀ i, C.good (s i)) :
    C.good (fun p => ⋃ i, s i p) := by
  classical
  have ht (k : Finset ι) : C.good (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using C.empty
    | insert i k _ ih => simpa using C.union (h i) ih
  simpa using ht Finset.univ

variable {Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def regular (s : P → Set X) (F : P × X → Y) (p : P) :=
  {x ∈ s p | F (p,x) = 0 ∧ Surjective (jac F (p,x))}

def persistent (s : P → Set X) (F : P × X → Y) (f : P × X → ℝ) (p : P) :=
  {x ∈ regular s F p | ∀ᶠ y in 𝓝 x, F (p,y) = 0 → f (p,y) = 0}

def Step (K : Set (P × X)) (s : P → Set X) (F : P × X → Y) :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → P × X → ℝ) (t : ι → P → Set X),
    (∀ i, AnalyticOnNhd ℝ (f i) K) ∧
    (∀ p x, x ∈ regular s F p → ∃ i, x ∈ t i p ∧ f i (p,x) = 0) ∧
    ∀ i, C.good (persistent (t i) F (f i))

theorem of_regular {K : Set (P × X)} (hK : IsCompact K) {s : P → Set X}
    (hs : ∀ p x, x ∈ s p → (p,x) ∈ K)
    (h : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (F : P × X → Y), AnalyticOnNhd ℝ F K → Step C K s F) : C.good s := by
  classical
  have H (n : ℕ) : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      (F : P × X → Y), finrank ℝ X < finrank ℝ Y+n → AnalyticOnNhd ℝ F K → C.good (regular s F) := by
    induction n with
    | zero =>
      intro Y _ _ _ F hn _
      refine C.mono (fun p x hx => ?_) C.empty
      have ht := (jac F (p,x)).toLinearMap.finrank_le_finrank_of_surjective hx.2.2
      omega
    | succ n ih =>
      intro Y _ _ _ F hn hF
      obtain ⟨ι,k,f,t,hf,ht,hgood⟩ := h Y F hF
      let : Fintype ι := k
      choose U hu hv using fun i => finite_rank_tests hK hF (hf i)
      let B := fun (i : ι) (g : ↥(U i)) => regular s (lift F g.val)
      have hb (i : ι) (g : ↥(U i)) : C.good (B i g) := by
        apply ih (Y × ℝ)
        · rw [finrank_prod,finrank_self]
          omega
        exact fun z hz => (hF z hz).prod (hu _ _ g.property z hz)
      refine C.mono ?_ (C.all (fun i => C.union (hgood i) (C.all (hb i))))
      intro p x hx
      obtain ⟨i,hi,h₀⟩ := ht p x hx
      refine mem_iUnion_of_mem i ?_
      rcases hv i p x hx.2.2 (hs _ _ hx.1) h₀ with h|⟨g,hg,hg₀,hr⟩
      · exact Or.inl ⟨⟨hi,hx.2⟩,h.mono fun _ h he => h (he.trans hx.2.1.symm)⟩
      exact Or.inr (mem_iUnion_of_mem (⟨g,hg⟩ : ↥(U i)) ⟨hx.1,Prod.ext hx.2.1 hg₀,hr⟩)
  have hz := H (finrank ℝ X+1) (Fin 0 → ℝ) (fun _ => 0) (by omega) (fun _ _ => analyticAt_const)
  refine C.mono ?_ hz
  exact fun _ _ hx => ⟨hx,rfl,fun y => ⟨0,Subsingleton.elim _ y⟩⟩

end Hilbert16.RegularCover
