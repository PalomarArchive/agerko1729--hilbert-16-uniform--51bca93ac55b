module

public import Hilbert16.Flags.Inverse

@[expose] public section

/-!
# Finitely many formal Taylor terms at a fixed exponent

A word specifies an ordered product of variables. A split removes
one strictly positive exponent, leaving a nonnegative residual.
Each residual has only finitely many predecessors of this kind.
-/

noncomputable section
open Set
namespace Hilbert16.Flags

structure Spectrum (n : ℕ) where
  M : AddSubmonoid (Exponent n)
  tree : TreeSupport (M : Set (Exponent n))
  nonneg : ∀ {a}, a ∈ M → 0 ≤ a

namespace Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R]

def generate (s : Set (Exponent n)) (hs : TreeSupport s) (hp : ∀ x ∈ s, 0 ≤ x) :
    Spectrum n where
  M := AddSubmonoid.closure s
  tree := hs.closure hp
  nonneg {a} h := by
    induction h using AddSubmonoid.closure_induction_left with
    | zero => exact le_rfl
    | add_left b hb c _ hc => exact add_nonneg (hp b hb) hc

variable (S : Spectrum n)

def On (x : Series n R) : Prop := x.support ⊆ S.M
def Increment (x : Series n R) : Prop := S.On x ∧ x.Positive

def splits (a : Exponent n) : Finset (Exponent n × Exponent n) :=
  Finset.antidiagonal S.tree.isPWO S.tree.isPWO a

theorem mem_splits {a : Exponent n} {p : Exponent n × Exponent n} :
    p ∈ S.splits a ↔ p.1 ∈ S.M ∧ p.2 ∈ S.M ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal

theorem coeff_mul {x y : Series n R} (hx : S.On x) (hy : S.On y) (a : Exponent n) :
    (x*y).coeff a = ∑ p ∈ S.splits a, x.coeff p.1 * y.coeff p.2 := by
  rw [Series.coeff_mul]
  refine Finset.sum_subset (fun p hp => ?_) ?_
  · obtain ⟨h₁,h₂,he⟩ := Series.mem_pairs.mp hp
    exact S.mem_splits.mpr ⟨hx h₁,hy h₂,he⟩
  · intro p hp hn
    by_cases h : x.coeff p.1 = 0
    · simp [h]
    · have h' : y.coeff p.2 = 0 := by
        by_contra he
        exact hn (Series.mem_pairs.mpr ⟨h,he,(S.mem_splits.mp hp).2.2⟩)
      simp [h']

theorem coeff_mul_zero {x y : Series n R} (hx : S.On x) (hy : S.On y) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [S.coeff_mul hx hy]
  apply Finset.sum_eq_single (0,0)
  · rintro ⟨p,q⟩ hp hn
    obtain ⟨h₁,h₂,h₃⟩ := S.mem_splits.mp hp
    change p+q = 0 at h₃
    obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg (S.nonneg h₁) (S.nonneg h₂)).mp h₃
    exact (hn rfl).elim
  · exact fun h => (h (S.mem_splits.mpr ⟨S.M.zero_mem,S.M.zero_mem,zero_add _⟩)).elim

theorem on_mul {x y : Series n R} (hx : S.On x) (hy : S.On y) : S.On (x*y) := by
  intro a ha
  obtain ⟨p,hp,q,hq,rfl⟩ := HahnSeries.support_mul_subset (x := x.val) (y := y.val) ha
  exact S.M.add_mem (hx hp) (hy hq)

theorem on_single (r : R) : S.On (Series.single 0 r) := by
  intro a ha
  have h : a = 0 := HahnSeries.eq_of_mem_support_single ha
  rw [h]
  exact S.M.zero_mem

theorem on_nonnegative {x : Series n R} (hx : S.On x) : x.Nonnegative := by
  intro a ha
  by_contra h
  exact ha.not_ge (S.nonneg (hx h))

theorem increment_of_zero {x : Series n R} (hx : S.On x) (h : x.coeff 0 = 0) :
    S.Increment x :=
  ⟨hx,fun a ha => ha.eq_or_lt.elim (fun he => he.symm ▸ h) (S.on_nonnegative hx a)⟩

theorem mul_increment {x y : Series n R} (hx : S.Increment x) (hy : S.On y) :
    S.Increment (x*y) :=
  S.increment_of_zero (S.on_mul hx.1 hy) (by rw [S.coeff_mul_zero hx.1 hy,hx.2 0 le_rfl,zero_mul])

/-- A word that can contribute to a coefficient at the requested exponent. -/
def permits (S : Spectrum n) : List I → Exponent n → Prop
  | [], a => a ∈ S.M
  | _ :: w, a => ∃ p ∈ S.splits a, 0 < p.1 ∧ S.permits w p.2

theorem mem_of_permits {a : Exponent n} {w : List I} (h : S.permits w a) : a ∈ S.M := by
  cases w with
  | nil => exact h
  | cons i w =>
    obtain ⟨p,hp,_⟩ := h
    obtain ⟨h₁,h₂,rfl⟩ := S.mem_splits.mp hp
    exact S.M.add_mem h₁ h₂

theorem finite_words [Finite I] (a : Exponent n) : {w : List I | S.permits w a}.Finite := by
  by_cases ha : a ∈ S.M
  swap
  · exact finite_empty.subset fun _ hw => (ha (S.mem_of_permits hw)).elim
  refine S.tree.isWF.induction (P := fun b => {w : List I | S.permits w b}.Finite) ha ?_
  intro b hb ih
  let D := {p ∈ (S.splits b : Set (Exponent n × Exponent n)) | 0 < p.1}
  have hD : D.Finite := (S.splits b).finite_toSet.subset inter_subset_left
  have H : (⋃ p ∈ D, (fun q : I × List I => q.1 :: q.2) ''
      (univ ×ˢ {w | S.permits w p.2})).Finite := by
    refine hD.biUnion (fun p hp => ?_)
    obtain ⟨_,hq,he⟩ := S.mem_splits.mp hp.1
    have hlt : p.2 < b := by rw [← he]; exact lt_add_of_pos_left _ hp.2
    exact (finite_univ.prod (ih p.2 hq hlt)).image _
  apply ((finite_singleton []).union H).subset
  intro w hw
  cases w with
  | nil => exact .inl rfl
  | cons i w =>
    obtain ⟨p,hp,hpos,hw⟩ := hw
    exact .inr (mem_iUnion₂.mpr ⟨p,⟨hp,hpos⟩,(i,w),⟨mem_univ _,hw⟩,rfl⟩)

def words (S : Spectrum n) (I : Type*) [Finite I] (a : Exponent n) : Finset (List I) :=
  (S.finite_words a).toFinset

theorem mem_words [Finite I] {w : List I} {a : Exponent n} :
    w ∈ S.words I a ↔ S.permits w a := Set.Finite.mem_toFinset _

end Spectrum
end Hilbert16.Flags
