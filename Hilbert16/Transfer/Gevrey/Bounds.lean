module

public import Hilbert16.Transfer.Gevrey.Truncate
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Fixed-order removal and exponential accuracy of nearby frozen
orders. The majorants shrink geometrically on the truncation range. -/

noncomputable section

namespace Hilbert16.Transfer.Gevrey

open Set Filter Topology
open Real (smoothTransition)

variable {v C h : ℝ} {a : ℕ → ℂ} {n m j : ℕ}

def major (C h : ℝ) (j : ℕ) := C * h^j * j.factorial

lemma major_nonneg (hC : 0 ≤ C) (hh : 0 ≤ h) (j) : 0 ≤ major C h j := by unfold major; positivity

lemma major_succ (C h : ℝ) (j) : major C h (j+1) = major C h j * (h*(j+1)) := by
  simp only [major,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma shrink (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : h*n ≤ 1/2) (hj : j < n) :
    major C h (j+1) ≤ major C h j / 2 := by
  have ht : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  rw [major_succ,div_eq_mul_inv,← one_div]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht hh).trans hn) (major_nonneg hC hh j)

lemma geometric (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : h*n ≤ 1/2) (hj : j ≤ n) :
    major C h j ≤ C * Real.exp (-(j:ℝ)/2) := by
  induction j with
  | zero => simp [major]
  | succ j ih =>
    have h' : j < n := hj
    have he : (1:ℝ)/2 ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
    calc
      _ ≤ major C h j / 2 := shrink hC hh hn h'
      _ ≤ (C * Real.exp (-(j:ℝ)/2)) * Real.exp (-1/2) := by
        rw [div_eq_mul_inv,← one_div]
        exact mul_le_mul (ih h'.le) he (by norm_num) (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ]; congr 2; ring

lemma tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2)
    (ha : ∀ j, m ≤ j → j < n → ‖a j‖ ≤ major C h j) : ‖sum a n - sum a m‖ ≤ 2 * major C h m := by
  have h' (k) (hk : m ≤ k) (hk' : k ≤ n) :
      ‖sum a k - sum a m‖ ≤ 2*major C h m - 2*major C h k := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hl : k < n := hk'
      rw [sum_succ,add_sub_right_comm]
      linarith [norm_add_le (sum a k-sum a m) (a k),ih hl.le,ha _ hk hl,shrink hC hh hn hl]
  linarith [h' _ hm le_rfl,major_nonneg hC hh n]

theorem fixed_order (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : (m:ℝ) ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (ha : ∀ j, m ≤ j → j < n → ‖a j‖ ≤ major C h j) :
    ‖truncate v a - sum a m‖ ≤ 2 * major C h m := by
  rw [truncate_eq hn,← prefix_eq (a := a) hm]
  exact tail hC hh (Nat.cast_le.mp (hm.trans hn)) hv fun j hj hj' =>
    (enabled_bound _ _ _).trans (ha _ hj hj')

theorem norm_le (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : 0 ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (ha : ∀ j < n, ‖a j‖ ≤ major C h j) : ‖truncate v a‖ ≤ 2*C := by
  simpa [sum_zero,major] using fixed_order (m := 0) hC hh (by simpa) hn hv (fun j _ hj => ha j hj)

/-- Freeze the order at any j between m and n. The smooth and
frozen expressions have exactly the same terms below m. -/
theorem frozen (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : (m:ℝ) ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (hj : m ≤ j) (hj' : j ≤ n) (ha : ∀ k, m ≤ k → k < n → ‖a k‖ ≤ major C h k) :
    ‖truncate v a - sum a j‖ ≤ 4*C * Real.exp (-(m:ℝ)/2) := by
  have h₁ := fixed_order hC hh hm hn hv ha
  have ht := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj') hh).trans hv
  have h₂ := tail hC hh hj ht fun k hk hk' => ha k hk (hk'.trans_le hj')
  have h₃ := geometric hC hh hv (hj.trans hj')
  have h₄ := dist_triangle (truncate v a) (sum a m) (sum a j)
  rw [dist_comm (sum a m),dist_eq_norm,dist_eq_norm,dist_eq_norm] at h₄
  linarith

end Hilbert16.Transfer.Gevrey

