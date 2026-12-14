module

public import Hilbert16.Connectors.Transfer
public import Hilbert16.Rescale
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Translation and anisotropic dilation of polynomial fields

Use a rectangular monomial index set. It includes all total
degrees up to d. Pairs with higher total degree can be assigned
zero coefficients without changing the transfer.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

def basis (i : Mon d) (a : ℝ) : Coeff d := fun j => if j = i then a else 0

theorem val_basis (i : Mon d) (a : ℝ) (z : Plane) :
    val (basis i a) z = a * z.1 ^ i.1.val * z.2 ^ i.2.val := by
  simp [val,basis,ite_mul]

theorem val_sum {ι : Type*} (s : Finset ι) (p : ι → Coeff d) (z : Plane) :
    val (∑ i ∈ s, p i) z = ∑ i ∈ s, val (p i) z := by
  simp only [val,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem val_scale (a : ℝ) (p : Coeff d) (z : Plane) :
    val (a • p) z = a * val p z := by
  simp [val,Finset.mul_sum,mul_assoc]

theorem val_sub (p q : Coeff d) (z : Plane) : val (p-q) z = val p z - val q z := by
  simp [val,sub_mul,Finset.sum_sub_distrib]

theorem represent {P : Poly} (hd : P.totalDegree ≤ d) : ∃ p : Coeff d, ∀ z, val p z = eval P z := by
  classical
  have hb (i : P.support) (j : Fin 2) : i.val j < d+1 :=
    Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support j i.property).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hd))
  let f := fun i : P.support => basis (⟨i.val 0,hb i 0⟩,⟨i.val 1,hb i 1⟩) (P.coeff i.val)
  refine ⟨∑ i, f i,fun z => ?_⟩
  rw [val_sum,eval_plane_sum]
  rw [← Finset.sum_attach P.support]
  apply Finset.sum_congr rfl
  intro i _
  simp [f,val_basis,mul_assoc]

def term (n i : ℕ) (a b : ℝ) := (n.choose i : ℝ) * a ^ (n-i) * b ^ i

private theorem expand_pow (a b t : ℝ) (n : Fin (d+1)) :
    ∑ i : Fin (d+1), term n.val i.val a b * t ^ i.val = (a + b*t)^n.val := by
  let f := fun i => term n.val i a b * t ^ i
  change (∑ i : Fin (d+1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,add_comm a,add_pow]
  have he : ∑ i ∈ Finset.range (d+1), f i = ∑ i ∈ Finset.range (n.val+1), f i := by
    symm
    refine Finset.sum_subset (Finset.range_mono n.isLt) ?_
    intro i _ hi
    have h : n.val < i := by simpa using hi
    simp [f,term,Nat.choose_eq_zero_of_lt h]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,term,mul_pow]
  ring

def chart (q : Plane) (r : ℝ) (z : Plane) : Plane :=
  (q.1 + r^2*z.1,q.2+r*z.2)

def expand (p : Coeff d) (q : Plane) (r : ℝ) (j : Mon d) :=
  ∑ i, p i * term i.1.val j.1.val q.1 (r^2) * term i.2.val j.2.val q.2 r

theorem val_expand (p : Coeff d) (q : Plane) (r : ℝ) (z : Plane) :
    val (expand p q r) z = val p (chart q r z) := by
  simp only [val,expand,chart,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← expand_pow q.1 (r^2) z.1 i.1,← expand_pow q.2 r z.2 i.2,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem expand_zero (p : Coeff d) (q : Plane) : expand p q 0 = basis (0,0) (val p q) := by
  funext j
  by_cases h₁ : j.1 = 0
  · by_cases h₂ : j.2 = 0
    · have hj : j = (0,0) := Prod.ext h₁ h₂
      simp [hj,expand,basis,term,val]
    have hn : j.2.val ≠ 0 := fun e => h₂ (Fin.ext e)
    have hj : j ≠ (0,0) := fun e => h₂ (congrArg Prod.snd e)
    simp [expand,basis,term,hn,hj]
  have hn : j.1.val ≠ 0 := fun e => h₁ (Fin.ext e)
  have hj : j ≠ (0,0) := fun e => h₁ (congrArg Prod.fst e)
  simp [expand,basis,term,hn,hj]

theorem analytic_expand (x : Coeff d × Plane × ℝ) :
    AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => expand y.1 y.2.1 y.2.2) x := by
  apply analyticAt_pi_iff.mpr
  intro j
  apply Finset.analyticAt_fun_sum
  intro i _
  have hp := ((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_fst (p := x) (𝕜 := ℝ))
  have hq : AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => y.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hr : AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => y.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (hp.mul ((analyticAt_const.mul ((analyticAt_fst.comp hq).fun_pow _)).mul ((hr.fun_pow _).fun_pow _))).mul
    ((analyticAt_const.mul ((analyticAt_snd.comp hq).fun_pow _)).mul (hr.fun_pow _))

def system (p : Data d) (q : Plane) : Plane := (val p.1 q,val p.2 q)

def normalize (p : Data d) (q : Plane) (r : ℝ) : Data d :=
  ((val p.1 q)⁻¹ • expand p.1 q r - basis (0,0) 1,(r / val p.1 q) • expand p.2 q r)

theorem den_normalize (p : Data d) (q : Plane) (r : ℝ) (z : Plane) :
    den (normalize p q r) z = val p.1 (chart q r z) / val p.1 q := by
  simp [den,normalize,val_sub,val_scale,val_basis,val_expand,div_eq_mul_inv,mul_comm]

theorem num_normalize (p : Data d) (q : Plane) (r : ℝ) (z : Plane) :
    num (normalize p q r) z = r * val p.2 (chart q r z) / val p.1 q := by
  simp [num,normalize,val_scale,val_expand,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem normalize_zero (p : Data d) {q : Plane} (h : val p.1 q ≠ 0) : normalize p q 0 = 0 := by
  unfold normalize
  rw [expand_zero]
  apply Prod.ext
  · funext i
    simp [basis,mul_ite,h]
  simp

theorem analytic_normalize (x : Data d × Plane × ℝ) (h : val x.1.1 x.2.1 ≠ 0) :
    AnalyticAt ℝ (fun y : Data d × Plane × ℝ => normalize y.1 y.2.1 y.2.2) x := by
  have ha : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => val y.1.1 y.2.1) x :=
    (analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
  have he : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => expand y.1.1 y.2.1 y.2.2) x :=
    (analytic_expand _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  have he' : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => expand y.1.2 y.2.1 y.2.2) x :=
    (analytic_expand _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact (((ha.inv h).smul he).sub analyticAt_const).prod
    (((analyticAt_snd.comp analyticAt_snd).div ha h).smul he')

end
end Hilbert16.Connector
