module

public import Hilbert16.Transfer.Annulus.Occupied

@[expose] public section

/-! If a letter exits the truncation, its slow degree or its
two opposite fast charges pay for the entire remainder. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable (k : ℕ) (κ : ℝ)

def aim (A : Site I) (k : ℕ) (κ : ℝ) := min (κ-1) (A.G.s*(k+1)*(A.Q-A.q).re)
lemma save_both (n : ℕ) : A.save w n n = A.G.s*n*(A.Q-A.q).re := by
  simp only [save,dist,Bool.false_eq_true,↓reduceIte,Complex.sub_re]; ring

def Enough (A : Site I) (k : ℕ) (κ : ℝ) (w : ℂ) (c d : Charge) :=
  ∃ a b u v, Saving c (k+1) a b ∧ Saving d (k+1) u v ∧
    A.aim k κ ≤ A.save w a b + c.high + (A.save w u v + d.high)

lemma enough (c d : Charge) (h : k < (c.plus d).common ∨ κ ≤ c.high+d.high+1) :
    A.Enough k κ w c d := by
  rcases h with he|he
  · simp only [Charge.common,Charge.plus] at he
    let n := k+1
    let a := min c.left n
    let b := min c.right n
    have hj : Saving c n a b := ⟨min_le_left _ _,min_le_left _ _,min_le_right _ _,min_le_right _ _⟩
    have hu : Saving d n (n-a) (n-b) := by constructor <;> simp only [a,b,n] <;> omega
    refine ⟨a,b,n-a,n-b,hj,hu,le_trans (min_le_right _ _) ?_⟩
    have hh : A.save w a b + A.save w (n-a) (n-b) = A.G.s*(k+1)*(A.Q-A.q).re := by
      rw [← Nat.cast_succ,← save_both]
      change _ = A.save w n n
      simp only [save,Nat.cast_sub hj.low,Nat.cast_sub hj.high]
      ring
    linarith [Nat.cast_nonneg (α:=ℝ) c.high,Nat.cast_nonneg (α:=ℝ) d.high]
  refine ⟨0,0,0,0,Saving.zero _ _,Saving.zero _ _,(min_le_left _ _).trans ?_⟩
  simp only [save,Nat.cast_zero,zero_mul,zero_add,mul_zero]
  linarith

lemma mismatch (h : A.gate k κ p ≠ A.front k κ p (.add i)) :
    A.Inside k κ p ∧ A.Enough k κ w (A.L.level p) (A.L.pitch i) := by
  have hi : A.Inside k κ p := by
    by_cases hh : A.gate k κ p=0
    · exact A.tail _ _ _ _ _ (A.inside _ _ _ (fun he => h (hh.trans he.symm)))
    exact A.inside _ _ _ hh
  refine ⟨hi,A.enough k κ _ _ ?_⟩
  by_contra! he
  have h₁ : A.gate k κ p=1 := by
    rw [gate,ite_eq_left ⟨hi.1,hi.2.1⟩]
    exact Gevrey.gate_one (by unfold Law.index; linarith [he.2,Nat.cast_nonneg (α:=ℝ) (A.L.pitch i).high])
  have h₂ : A.front k κ p (.add i)=1 := by
    have hp : A.L.Good ((.add i,false)::p) := ⟨hi.1,True.intro,by simp⟩
    rw [front,gate,A.common_add,ite_eq_left ⟨hp,he.1⟩,A.index_add]
    exact Gevrey.gate_one (by rw [Nat.cast_add]; exact he.2.le)
  exact h (h₁.trans h₂.symm)

end Site
end Hilbert16.Transfer.Sector.Annulus
