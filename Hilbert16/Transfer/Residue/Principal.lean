module

public import Hilbert16.Transfer.Clusters.Lattice
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! Principal parts of the rational resolvent. Each pole is
indexed by its ordered pair of charges, independently of all
cutoffs and choices of elimination. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}

open PowerSeries

def regular (u : Charge) (c : ℂ) (a : Charge) := u = a ∨ value a c ≠ value u c
def factor (u : Charge) (c : ℂ) (a : Charge) : PowerSeries ℂ :=
  if u = a then 1 else X * (X + C (value a c-value u c))⁻¹

def series (u : Charge) (c : ℂ) (l : List Charge) := (l.map (factor u c)).prod

def part (u : Charge) (n : ℕ) (c : ℂ) (l : List Charge) :=
  if n < l.length then coeff (l.length-(n+1)) (series u c l) else 0

lemma fac (ha : regular u c a) : factor u c a * (X+C (value a c-value u c)) = X := by
  unfold factor
  split
  · rename_i he; simp [he]
  rename_i he
  rw [mul_assoc,PowerSeries.inv_mul_cancel, mul_one]
  simpa using sub_ne_zero.mpr (ha.resolve_left he)

lemma split_fac (ha : regular u c a) (hb : regular u c b) :
    C (value b c-value a c)*series u c (a::b::l) = X*(series u c (a::l)-series u c (b::l)) := by
  rw [show C (value b c-value a c) = (X+C (value b c-value u c))-(X+C (value a c-value u c)) by
    simp only [map_sub]; ring]
  simp only [series,List.map_cons,List.prod_cons]
  linear_combination factor u c a * (l.map (factor u c)).prod * fac hb -
    factor u c b * (l.map (factor u c)).prod * fac ha

lemma perm (h : l.Perm k) (u n c) : part u n c l = part u n c k := by
  simp only [part,h.length_eq,series,(h.map (factor u c)).prod_eq]

theorem delete (ha : regular u c a) (hb : regular u c b) (l : List Charge) (n : ℕ) :
    (value b c-value a c)*part u n c (a::b::l) = part u n c (a::l)-part u n c (b::l) := by
  simp only [part,List.length_cons]
  by_cases h : n < l.length + 1
  · rw [ite_eq_left (Nat.lt_succ_of_lt h),ite_eq_left h,ite_eq_left h,← coeff_C_mul,split_fac ha hb,
      show l.length+1+1-(n+1)=(l.length+1-(n+1))+1 by omega,coeff_succ_X_mul,map_sub]
  by_cases e : n < l.length + 1 + 1
  · rw [ite_eq_left e,ite_eq_right h,ite_eq_right h,← coeff_C_mul,split_fac ha hb,
      show l.length+1+1-(n+1)=0 by omega,coeff_zero_X_mul,sub_zero]
  simp [h,e]

lemma divisible (hu : u ∉ l) : (X:PowerSeries ℂ)^l.length ∣ series u c l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at hu
    rw [List.length_cons,pow_succ']
    exact mul_dvd_mul (show X ∣ factor u c a by simp [factor,hu.1]) (ih hu.2)

lemma absent (hu : u ∉ l) (n c) : part u n c l=0 := by
  unfold part
  split
  · obtain ⟨r,hr⟩ := divisible (c := c) hu
    rw [hr,coeff_X_pow_mul']
    simp [show ¬ l.length ≤ l.length-(n+1) by omega]
  rfl

lemma repeated (u a : Charge) (n m : ℕ) (c : ℂ) :
    part u n c (List.replicate (m+1) a) = if u=a ∧ n=m then 1 else 0 := by
  by_cases h : u=a
  swap
  · simp [h,absent (show u ∉ List.replicate (m+1) a by simp [h])]
  subst a
  have he : series u c (List.replicate (m+1) u) = 1 := by simp [series,factor]
  simp only [part,List.length_replicate,he,coeff_one,true_and]
  split_ifs <;> first | rfl | omega

end Residue
end Hilbert16.Transfer.Cluster

