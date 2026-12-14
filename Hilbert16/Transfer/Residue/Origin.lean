module

public import Hilbert16.Transfer.Residue.Model

@[expose] public section

/-! The zero charge is isolated within each word by the
spread condition, uniformly even at real slopes. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ} {G : Cost A}
open Rates (order)

def free (hA : 0 < A) : Cost A := ⟨1,1,hA,Nat.zero_lt_succ _,le_rfl⟩

@[simp] lemma free_constant (hA : 0 < A) : (free hA).constant = 1 := by simp [Cost.constant,free]

lemma Spread.origin (h : Spread A c l) (hA : 0 < A) (h₀ : 0 ∈ l) : (free hA).Safe 0 c l := by
  refine ⟨by simp [free]; positivity,fun b hb hne => ?_⟩
  obtain ⟨k,hk⟩ := separate h₀ hb hne
  have hp : ([0,b] : List Charge).Subperm l := ((List.sublist_append_left [0,b] k).subperm).trans hk.symm.subperm
  obtain ⟨u,hu,he⟩ := h 0 [b] hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  have ht : A ≤ ‖value b c‖ := by
    rcases hu with rfl|rfl
    · simp at he; linarith
    simpa using he
  have hv : 4/A ≤ margin A := le_max_right _ _
  rw [div_le_iff₀ hA] at hv
  simp only [free,Nat.cast_one,mul_one,value_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_right ht (margin_pos A).le]

lemma Spread.simple (h : Spread A c l) (hA : 0 < A) (he : (basis (0,n)).Subperm l) : n = 0 := by
  rw [basis,List.replicate_succ] at he
  obtain ⟨u,hu,hv⟩ := h _ _ he
  have hz : u=0 := List.eq_of_mem_replicate (n := n+1) (by simpa only [List.replicate_succ] using hu)
  simp only [hz,List.length_replicate,value_zero,norm_zero] at hv
  by_contra hn
  have hi : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (mul_pos hA hi).not_ge hv

lemma Spread.project (h : Spread A c l) (hA : 0 < A) :
    AnalyticAt ℂ (fun c => part 0 0 c l) c ∧ ‖part 0 0 c l‖ ≤ (free hA).norming (order l) := by
  by_cases h₀ : 0 ∈ l
  · simpa using Cost.project (h.origin hA h₀) h 0
  simp only [absent h₀,norm_zero]
  exact ⟨analyticAt_const,((free hA).positive _).le⟩

lemma origin_estimate {T d : ℝ} (h : Cone c z A T l) (hg : ∀ b ∈ l, b ≠ 0 → d ≤ total b c z) :
    ‖kernel l (c,z) - part 0 0 c l‖ ≤ Real.exp (-d/2)*(free h.pos).norming (order l) := by
  by_cases h₀ : 0 ∈ l
  swap
  · rw [absent h₀,sub_zero]
    exact bound_kernel _ h fun b hb => hg _ hb (by rintro rfl; exact h₀ hb)
  have ht : Spread A c l := h.spread
  have hv : Select (free h.pos) {(0,0)} c z d l := by
    refine ⟨?_,?_⟩
    · simp only [Finset.mem_singleton,forall_eq]
      exact ht.origin h.pos h₀
    rintro ⟨a,n⟩ ha hd
    have he : a=0 := by_contra fun hh => (hg a (ha.subset (by simp [basis])) hh).not_gt hd
    subst a
    simp [ht.simple h.pos ha]
  simpa [error,term,basis] using hv.error_bound h

lemma Grid.Zone.next {T : ℝ} {R : Grid} (h : R.Zone A T c z) (ha : a ∈ R.S) (hne : a ≠ 0) :
    R.ω*(c*z).re ≤ total a c z := by
  have hp := h.lower ha
  have hv := h.first
  have hu := h.second
  obtain ⟨hi,hj⟩ := R.positive ha
  rcases R.distance ha R.S.zero_mem hne with h₁|⟨h₁,h₂⟩
  · simp only [Prod.fst_zero,sub_zero,abs_of_nonneg hi] at h₁
    have h₀ : (c*z).re ≤ z.re/2 := by
      linarith [h.2.2.2.2.1,mul_le_mul_of_nonneg_right R.one hu.le]
    linarith [mul_nonneg hj hu.le,mul_le_mul h₁ h₀ hu.le hi]
  change a.1=0 at h₁
  have he : R.shift a=a.2 := by simp [Grid.shift,h₁]
  simp only [Prod.snd_zero,sub_zero,← he,abs_of_nonneg hj] at h₂
  linarith [mul_le_mul_of_nonneg_right h₂ hu.le,mul_nonneg hi hv.le]

end Residue
end Hilbert16.Transfer.Cluster

