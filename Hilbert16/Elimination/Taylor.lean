module

public import Hilbert16.Elimination.Coefficients
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Taylor expansion at a derivative centre (§8.5)

Using Lagrange remainders allows an exact formula with the two
top derivatives sampled at possibly different intermediate points.
-/

noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination

def jet (f : ℝ → ℝ) (z : ℝ) (k : ℕ) : ℝ := iteratedDeriv k f z

def value (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  g * u ^ m / m.factorial + ∑ i ∈ Finset.range (m-1), c i * u ^ i / i.factorial

variable {m : ℕ} {z y : ℝ} {f : ℝ → ℝ}

theorem analytic_derivative (h : AnalyticAt ℝ f z) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k f) z := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem taylor_center (hm : 2 ≤ m) (hf : AnalyticOnNhd ℝ f (uIcc z y))
    (hcenter : jet f z (m-1) = 0) :
    ∃ p ∈ uIcc z y, ∃ q ∈ uIcc z y,
      jet f y (m-1) = jet f p m * (y-z) ∧ f y = value m (jet f q m) (jet f z) (y-z) := by
  have h₁ : m-1+1 = m := by omega
  by_cases he : z = y
  · subst y
    refine ⟨z,left_mem_uIcc,z,left_mem_uIcc,by simpa using hcenter,?_⟩
    rw [value,sub_self,zero_pow (show m ≠ 0 by omega),mul_zero,zero_div,zero_add,
      Finset.sum_eq_single 0]
    · simp [jet]
    · intro i _ hi; simp [hi]
    · simp [show 0 < m-1 by omega]
  have hu := uniqueDiffOn_uIcc he
  let w := iteratedDeriv (m-1) f
  have hw : AnalyticOnNhd ℝ w (uIcc z y) := fun x hx => analytic_derivative (hf x hx) _
  obtain ⟨p,hp,he₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) he (hw.contDiffOn hu)
  obtain ⟨q,hq,he₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m-1) he (hf.contDiffOn hu)
  refine ⟨p,uIoo_subset_uIcc_self hp,q,uIoo_subset_uIcc_self hq,?_,?_⟩
  · rw [taylor_within_zero_eval,show w z = 0 from hcenter,sub_zero,
      zero_add,iteratedDeriv_one,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at he₁
    have h : deriv w = iteratedDeriv m f := by unfold w; rw [← iteratedDeriv_succ,h₁]
    rw [h] at he₁
    exact he₁
  · have he (i : ℕ) : iteratedDerivWithin i f (uIcc z y) z = jet f z i :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hf _ left_mem_uIcc).contDiffAt left_mem_uIcc
    rw [taylor_within_apply,Finset.sum_range_succ,h₁] at he₂
    simp only [he,hcenter,smul_eq_mul,mul_zero,add_zero] at he₂
    unfold value
    rw [sub_eq_iff_eq_add] at he₂
    rw [he₂]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem value_rescale (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (s u : ℝ) :
    value m g c u / s^m = value m g (quotients m c s) (u/s) := by
  unfold value quotients
  rw [add_div,div_pow]
  congr 1
  · ring
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : s^m = s^(m-j) * s^j := by
    rw [← pow_add,Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
  rw [he,mul_inv_rev,div_pow]
  ring

def leading (m : ℕ) (g : ℝ) (c : ℕ → ℝ) : Polynomial ℝ :=
  centered m (g * g⁻¹^m / m.factorial) (fun j => c j * g⁻¹^j / j.factorial)

theorem leading_eval (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (u : ℝ) :
    (leading m g c).eval u = value m g c (u/g) := by
  simp only [leading,centered,value,eval_add,eval_finsetSum,eval_monomial,
    div_eq_mul_inv,mul_pow]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun j _ => by ring

theorem leading_order {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0) (hc : ∃ i < m-1, c i ≠ 0) (u : ℝ) :
    analyticOrderAt (fun t => (leading m g c).eval t) u < (m : ℕ∞) := by
  have h (j : ℕ) (a : ℝ) (ha : a ≠ 0) : a * g⁻¹ ^ j / (j.factorial:ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ (inv_ne_zero hg))) (by positivity)
  obtain ⟨j,hj,hc⟩ := hc
  exact centered_order (h _ _ hg) ⟨j,hj,h _ _ hc⟩ u

end Hilbert16.Elimination
