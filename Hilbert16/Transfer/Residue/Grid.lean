module

public import Hilbert16.Transfer.Residue.Family

@[expose] public section

/-! Rational rates in a one-sided cone. After a fixed shear
their two coordinates are nonnegative lattice multiples. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}

structure Grid where
  ω : ℝ
  K : ℝ
  pos : 0 < ω
  one : 1 ≤ K

namespace Grid
variable (R : Grid)

def shift (a : Charge) := a.2 + R.K*a.1

def charge (i j : ℕ) : Charge := (R.ω*i,R.ω*j - R.K*(R.ω*i))

@[simp] lemma shift_charge (i j) : R.shift (R.charge i j) = R.ω*j := by simp [shift,charge]

def S : AddSubmonoid Charge where
  carrier := {a | ∃ i j, a=R.charge i j}
  zero_mem' := ⟨0,0,by ext <;> simp [charge]⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,m,rfl⟩
    exact ⟨i+k,j+m,by ext <;> simp [charge] <;> ring⟩

lemma kpos : 0 < R.K := zero_lt_one.trans_le R.one

lemma positive (ha : a ∈ R.S) : 0 ≤ a.1 ∧ 0 ≤ R.shift a := by
  obtain ⟨i,j,rfl⟩ := ha
  rw [shift_charge]
  exact ⟨mul_nonneg R.pos.le (Nat.cast_nonneg _),mul_nonneg R.pos.le (Nat.cast_nonneg _)⟩

lemma finite (H B : ℝ) : {a ∈ R.S | a.1 ≤ H ∧ R.shift a ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (H/R.ω)
  obtain ⟨M,hM⟩ := exists_nat_gt (B/R.ω)
  refine ((finite_Iio N).image2 R.charge (finite_Iio M)).subset ?_
  rintro _ ⟨⟨i,j,rfl⟩,hi,hj⟩
  change R.ω*i ≤ H at hi
  rw [R.shift_charge] at hj
  exact ⟨i,Nat.cast_lt.mp (((le_div_iff₀ R.pos).mpr (by rwa [mul_comm])).trans_lt hN),
    j,Nat.cast_lt.mp (((le_div_iff₀ R.pos).mpr (by rwa [mul_comm])).trans_lt hM),rfl⟩

lemma discrete {i j : ℕ} (h : i ≠ j) : R.ω ≤ |R.ω*i-R.ω*j| := by
  rw [← mul_sub,abs_mul,abs_of_pos R.pos]
  apply le_mul_of_one_le_right R.pos.le
  rcases lt_or_gt_of_ne h with h|h
  · have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs ((i:ℝ)-j)]
  have hi : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  linarith [le_abs_self ((i:ℝ)-j)]

lemma distance (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) :
    R.ω ≤ |a.1-b.1| ∨ (a.1=b.1 ∧ R.ω ≤ |a.2-b.2|) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨s,t,rfl⟩ := hb
  by_cases he : i=s
  · subst s
    have ht : j ≠ t := by rintro rfl; exact hne rfl
    exact Or.inr ⟨rfl,by simpa [charge] using R.discrete ht⟩
  exact Or.inl (R.discrete he)

lemma across (a b : Charge) (c : ℂ) :
    |a.1-b.1| * |c.im| ≤ ‖value a c-value b c‖*‖c‖ := by
  have ht := Complex.abs_im_le_norm ((starRingEnd ℂ (value a c-value b c))*c)
  rw [norm_mul,Complex.norm_conj] at ht
  refine le_trans ?_ ht
  rw [← abs_mul]
  apply le_of_eq
  congr 1
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    value,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re]
  ring

lemma gap (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) (hc : ‖c‖ ≤ 1) :
    R.ω*|c.im| ≤ ‖value a c-value b c‖ := by
  rcases R.distance ha hb hne with h|⟨he,h⟩
  · exact ((mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (across a b c)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hc)
  rw [← value_sub,value,Prod.fst_sub,Prod.snd_sub,he,sub_self,Complex.ofReal_zero,zero_add,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul h (Complex.abs_im_le_norm c) (abs_nonneg _) (abs_nonneg _)

end Grid
end Residue
end Hilbert16.Transfer.Cluster

