module

public import Hilbert16.Interior.Homological

@[expose] public section

/-! # The ordinary parameter block and rational profile weights -/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology

noncomputable section

abbrev Space (P : Type) (n : ℕ) := P × (Fin n → ℝ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def blocks : Fin (n+1) → Space P n →L[ℝ] Space P n :=
  Fin.cases ((ContinuousLinearMap.fst ℝ _ _).prod 0)
    (fun i => (0 : Space P n →L[ℝ] P).prod
      (((ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i).comp (ContinuousLinearMap.proj i)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

@[simp] theorem blocks_zero (x : Space P n) : blocks 0 x = (x.1,0) := rfl

@[simp] theorem blocks_succ (i : Fin n) (x : Space P n) :
    blocks i.succ x = (0,Pi.single i (x.2 i)) := rfl

theorem weighted_sum (r : Fin (n+1) → ℝ) (x : Space P n) :
    ∑ i, r i • blocks i x = (r 0 • x.1,fun j => r j.succ * x.2 j) := by
  rw [Fin.sum_univ_succ]
  ext j
  · simp [Prod.fst_sum]
  simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]

def profile (r : Fin n → ℤ) : Diagonal (Space P n) n where
  rate := Fin.cases 0 r
  proj := blocks
  decomp x := by simpa using weighted_sum (fun _ => 1) x
  orth i j x := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [Ne.symm (Fin.succ_ne_zero j)]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        by_cases h : i = j
        · subst j; simp
        simp [h]
  bound i := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    induction i using Fin.cases with
    | zero => simp [Prod.norm_def]
    | succ i =>
      rw [blocks_succ,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      by_cases he : j = i
      · subst j
        simpa using (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
      simp [he]

theorem profile_velocity (r : Fin n → ℤ) (x : Space P n) :
    (profile r).velocity x = (0,fun i => (r i:ℝ)*x.2 i) := by
  unfold velocity
  change ∑ i, ((Fin.cases (motive := fun _ => ℤ) 0 r i:ℤ):ℝ) • blocks i x = _
  simp [weighted_sum]

theorem denominator (s : Finset ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ r ∈ s, ∃ m : ℤ, (d:ℝ)*(r:ℝ) = m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨d,hd,hr⟩ := ih
    refine ⟨d*r.den,mul_pos hd r.den_pos,fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      refine ⟨(d:ℤ)*r.num,?_⟩
      have he : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
      rw [Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,mul_div_cancel₀ _ he]
    obtain ⟨m,hm⟩ := hr q hq
    refine ⟨(r.den:ℤ)*m,?_⟩
    rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← hm]
    ring

end
end Hilbert16.Interior.Diagonal
