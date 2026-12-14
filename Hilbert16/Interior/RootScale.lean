module

public import Hilbert16.Interior.RootShift
public import Hilbert16.Interior.Balance

@[expose] public section

/-!
# A finite list of scales for a polynomial root

At a nonzero root at least two monomials have comparable
modulus. The resulting scales depend only on the coefficients
and the two indices.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

theorem comparable_terms {v : Coeff m} (hv : v ≠ 0) (h₀ : ∑ i, v i = 0) :
    ∃ i j, i < j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧
      ‖v i‖ ≤ (m+1:ℕ)*‖v j‖ ∧ ‖v j‖ ≤ (m+1:ℕ)*‖v i‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hn : v i ≠ 0 := by
    intro h
    apply hv
    funext j
    simpa [h] using hi _ (Finset.mem_univ j)
  let s := Finset.univ.erase i
  have hs : ∑ j ∈ s, v j = -v i :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans h₀)
  have hs' : s.Nonempty := by
    by_contra! h
    simp [h] at hs
    exact hn hs
  obtain ⟨j,hj,hk⟩ := Finset.exists_max_image s (fun j => ‖v j‖) hs'
  have hp : (1:ℝ) ≤ (m+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 m
  have h₁ : ‖v i‖ ≤ (m+1:ℕ)*‖v j‖ := by
    calc
      _ = ‖∑ k ∈ s, v k‖ := by rw [hs,norm_neg]
      _ ≤ ∑ k ∈ s, ‖v k‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ s, ‖v j‖ := Finset.sum_le_sum hk
      _ ≤ ∑ _ : Fin (m+1), ‖v j‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ = _ := by simp
  have h₂ : ‖v j‖ ≤ (m+1:ℕ)*‖v i‖ :=
    (hi _ (Finset.mem_univ j)).trans (le_mul_of_one_le_left (norm_nonneg _) hp)
  have hn' : v j ≠ 0 := by intro h; simp [h] at h₁; exact hn h₁
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h|h
  · exact ⟨j,i,h,hn',hn,h₂,h₁⟩
  exact ⟨i,j,h,hn,hn',h₁,h₂⟩

def rootScale (a : Coeff m) (i j : Fin (m+1)) :=
  (‖a i‖ / ‖a j‖) ^ ((j.val-i.val:ℕ):ℝ)⁻¹

private theorem compare_power {x y C : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 1 ≤ C)
    (hn : 0 < n) (he : x^n ≤ C*y^n) : x ≤ C*y := by
  refine (pow_le_pow_iff_left₀ hx (mul_nonneg (zero_le_one.trans hc) hy) hn.ne').mp ?_
  rw [mul_pow]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy _))
  simpa using (pow_le_pow_right₀ hc hn)

theorem comparable_scale {a : Coeff m} {z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) (he : poly a z = 0) :
    ∃ i j, i < j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ 0 < rootScale a i j ∧
      ‖z‖ ≤ (m+1:ℕ)*rootScale a i j ∧ rootScale a i j ≤ (m+1:ℕ)*‖z‖ := by
  obtain ⟨i,j,hij,hi,hj,h₁,h₂⟩ := comparable_terms (dilate_nonzero ha hz) he
  have hi' : 0 < ‖a i‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hi)
  have hj' : 0 < ‖a j‖ := norm_pos_iff.mpr (left_ne_zero_of_mul hj)
  have hz' := norm_pos_iff.mpr hz
  let S := rootScale a i j
  let n := j.val-i.val
  let C : ℝ := (m+1:ℕ)
  have hc : 1 ≤ C := by simp [C]
  have hn : 0 < n := by unfold n; omega
  have hS : 0 < S := Real.rpow_pos_of_pos (div_pos hi' hj') _
  have hs : S^n = ‖a i‖/‖a j‖ := Real.rpow_inv_natCast_pow (le_of_lt (div_pos hi' hj')) hn.ne'
  let K := ‖a j‖*‖z‖^i.val
  have hk : 0 < K := by unfold K; positivity
  have hki : ‖dilate a z i‖ = S^n*K := by
    simp only [dilate,norm_mul,norm_pow,hs,K,← mul_assoc,div_mul_cancel₀ _ hj'.ne']
  have hkj : ‖dilate a z j‖ = ‖z‖^n*K := by
    simp only [dilate,norm_mul,norm_pow,K]
    rw [show j.val = n+i.val by unfold n; omega,pow_add]
    ring
  rw [hki,hkj,← mul_assoc (↑(m+1):ℝ)] at h₁ h₂
  exact ⟨i,j,hij,norm_pos_iff.mp hi',norm_pos_iff.mp hj',hS,
    compare_power hz'.le hS.le hc hn (le_of_mul_le_mul_right h₂ hk),
    compare_power hS.le hz'.le hc hn (le_of_mul_le_mul_right h₁ hk)⟩

end Hilbert16.Interior.Scalar
