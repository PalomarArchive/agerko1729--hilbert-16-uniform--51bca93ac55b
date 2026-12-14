module

public import Hilbert16.Interior.SceneOrder

@[expose] public section

/-! # Multiplicity after an inner rescaling -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar

variable {m : ℕ} {a : Coeff m} {i : Fin (m+1)}

theorem shift_origin (a : Coeff m) : shift a 0 = a := by
  funext i
  unfold shift
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · simp [Nat.choose_eq_zero_of_lt h]
    simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  simp

theorem origin (a : Coeff m) : poly a 0 = a 0 := by rw [← shift_zero,shift_origin]

structure Leading (a : Coeff m) (i : Fin (m+1)) : Prop where
  higher : ∀ k, i < k → a k = 0
  active : a i ≠ 0

namespace Leading
variable (h : Leading a i)
include h

theorem nonzero : a ≠ 0 := fun he => h.active (congrFun he i)

theorem shift_top (y : ℂ) : shift a y i = a i := by
  unfold shift
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    simp [h.higher k hl]
  simp

theorem bound (y : ℂ) {l : Fin (m+1)} (ho : Order (shift a y) l) : l ≤ i := by
  by_contra! hl
  exact h.active ((h.shift_top y).symm.trans (ho.lower i hl))

theorem shift_next (y : ℂ) {j : Fin (m+1)} (hj : j.val+1 = i.val) (hz : a j = 0) :
    shift a y j = a i * (i.val:ℂ) * y := by
  unfold shift
  rw [Finset.sum_eq_single i]
  · rw [← hj]
    simp
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · rcases lt_or_eq_of_le (show k ≤ j by omega) with ht|rfl
      · simp [Nat.choose_eq_zero_of_lt ht]
      simp [hz]
    simp [h.higher k hl]
  simp

theorem drop {j : Fin (m+1)} (hj : j.val+1 = i.val) (hz : a j = 0)
    (ha : ∃ k, k < i ∧ a k ≠ 0) (y : ℂ) {l : Fin (m+1)} (ho : Order (shift a y) l) : l < i := by
  refine lt_of_le_of_ne (h.bound y ho) ?_
  rintro rfl
  have he := ho.lower j (by omega)
  rw [h.shift_next y hj hz] at he
  have hy : y = 0 := (mul_eq_zero.mp he).resolve_left (mul_ne_zero h.active (by exact_mod_cast (show l.val ≠ 0 by omega)))
  rw [hy,shift_origin] at ho
  obtain ⟨k,hk,hn⟩ := ha
  exact hn (ho.lower k hk)

end Leading
end Hilbert16.Interior.Scene

