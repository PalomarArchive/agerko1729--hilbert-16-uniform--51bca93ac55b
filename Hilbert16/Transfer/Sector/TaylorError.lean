module

public import Hilbert16.Transfer.Sector.Composition

@[expose] public section

/-! Uniform composition error for each finite order. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}
namespace Series
variable (u : ℕ → ℂ) (k j : ℕ)

def size (k : ℕ) (B : ℝ) := 2*((k:ℝ)*B)^(k+1)+(words k).card*B^k

variable {k u} (h : ∀ i≤k, ‖u i‖ ≤ B) (hx : ‖x‖ ≤ 1)
include h

lemma positive_le (hx : ‖x‖ ≤ 1) : ‖positive u k x‖ ≤ k*B*‖x‖ := by
  have ht (i) (hi : i∈Finset.Icc 1 k) : ‖x^i*u i‖ ≤ ‖x‖*B := by
    obtain ⟨hv,he⟩ := Finset.mem_Icc.mp hi
    rw [norm_mul,norm_pow]
    exact mul_le_mul ((pow_le_pow_of_le_one (norm_nonneg _) hx hv).trans_eq (pow_one _))
      (h i he) (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  ring

lemma major (hb : 1 ≤ B) (a : Word) (ha : a∈words k) : ‖term u a‖ ≤ B^k := by
  obtain ⟨hv,he⟩ := (mem k).mp ha
  have hu : ‖((-1:ℂ)^(a.1+1)/a.1)‖ ≤ 1 := by
    by_cases hn : a.1=0
    · simp [hn]
    simp only [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
    have hs : 1 ≤ (a.1:ℝ) := Nat.one_le_cast.mpr (by omega)
    exact (div_le_one (by linarith)).mpr hs
  rw [term,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans (le_trans ?_ (pow_le_pow_right₀ hb hv))
  rw [norm_prod]
  have hg := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg (u (a.2 i))) (fun i _ => h _ (he i).2)
  simpa using hg

lemma lost (hb : 1 ≤ B) (hx : ‖x‖ ≤ 1) :
    ‖Complex.logTaylor (k+1) (positive u k x)-eval (coeff u) k x‖ ≤
      (words k).card*B^k*‖x‖^(k+1) := by
  rw [polynomial,firstTerms,← Finset.sum_sub_distrib]
  have ht (a : Word) (ha : a ∈ words k) :
      ‖x^degree a*term u a - if degree a ≤ k then x^degree a*term u a else 0‖ ≤ ‖x‖^(k+1)*B^k := by
    split_ifs with hu
    · rw [sub_self,norm_zero]; positivity
    rw [sub_zero,norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)) (major h hb a ha) (norm_nonneg _) (by positivity)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring))

theorem approximate (hb : 1 ≤ B) (hx : ‖x‖ ≤ 1) (hy : k*B*‖x‖ ≤ 1/2) :
    ‖Complex.log (1+positive u k x)-eval (coeff u) k x‖ ≤ size k B*‖x‖^(k+1) := by
  have he := positive_le h hx
  have ha := (taylor k (he.trans hy)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he _) (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.logTaylor (k+1) (positive u k x)) _).trans
    ((add_le_add ha (lost h hb hx)).trans_eq ?_)
  rw [size,mul_pow]; ring

end Series
end Hilbert16.Transfer.Sector.LogCircle
