module

public import Hilbert16.Interior.JetBound

@[expose] public section

/-! # A depressed monic polynomial has a smaller jet order (§12.14) -/

noncomputable section
open Set
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def depressed (z : Coeff m × ℂ) : ℂ := z.2^(m+2) + poly z.1 z.2

theorem analytic_depressed (z : Coeff m × ℂ) : AnalyticAt ℂ depressed z :=
  (analyticAt_snd.fun_pow _).add (analytic_poly _)

theorem past_degree (a : Coeff m) {j : ℕ} (h : m < j) (z : ℂ) : iteratedDeriv j (poly a) z = 0 := by
  rw [poly_deriv]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Nat.descFactorial_of_lt (show i.val < j by omega)]

theorem depressed_jet (a : Coeff m) (j : ℕ) (z : ℂ) :
    jet depressed j (a,z) = ((m+2).descFactorial j:ℂ)*z^(m+2-j) + iteratedDeriv j (poly a) z := by
  change iteratedDeriv j (fun t : ℂ => t ^ (m+2) + poly a t) z = _
  have h : ContDiffAt ℂ j (fun t : ℂ => t ^ (m+2)) z := contDiffAt_id.pow _
  rw [iteratedDeriv_fun_add h (at_poly a z).contDiffAt]
  simp

theorem depressed_top (a : Coeff m) (z : ℂ) :
    jet depressed (m+2) (a,z) = ((m+2).factorial:ℂ) := by
  rw [depressed_jet,past_degree _ (by omega)]
  rw [Nat.descFactorial_self]
  simp

theorem depressed_lower {a : Coeff m} (h : a ≠ 0) (z : ℂ) : 0 < size (m+1) depressed (a,z) := by
  by_cases hz : z = 0
  · obtain ⟨j,hj,h⟩ := high h z
    apply size_pos (j := j) (by omega)
    rw [depressed_jet,show z^(m+2-j) = 0 from hz.symm ▸ zero_pow (by omega),mul_zero,zero_add]
    exact h
  apply size_pos le_rfl
  rw [depressed_jet,past_degree _ (by omega),add_zero]
  refine mul_ne_zero ?_ (pow_ne_zero _ hz)
  have hp : 0 < (m+2).descFactorial (m+1) := Nat.descFactorial_pos.mpr (by omega)
  exact_mod_cast hp.ne'

theorem depressed_bounds {K : Set (Coeff m)} (hk : IsCompact K) (hn : (0 : Coeff m) ∉ K)
    {D : Set ℂ} (hd : IsCompact D) :
    ∃ c > 0, ∃ C > 0, ∀ a ∈ K, ∀ z ∈ D,
      c ≤ size (m+1) depressed (a,z) ∧ size (m+2) depressed (a,z) ≤ C := by
  let S := K ×ˢ D
  have hs : IsCompact S := hk.prod hd
  have hf : AnalyticOnNhd ℂ depressed S := fun z _ => analytic_depressed z
  obtain ⟨C,hC⟩ := hs.bddAbove_image (size_continuous (m := m+2) hf)
  by_cases hne : S.Nonempty
  · obtain ⟨w,hw,he⟩ := hs.exists_isMinOn hne (size_continuous (m := m+1) hf)
    have h₀ : 0 < size (m+1) depressed w := depressed_lower (fun h => hn (h ▸ hw.1)) w.2
    refine ⟨_,h₀,max C 1,zero_lt_one.trans_le (le_max_right ..),fun a ha z hz => ?_⟩
    have hw : (a,z) ∈ S := ⟨ha,hz⟩
    exact ⟨he hw,(hC (mem_image_of_mem _ hw)).trans (le_max_left ..)⟩
  exact ⟨1,zero_lt_one,1,zero_lt_one,fun a ha z hz => (hne ⟨(a,z),ha,hz⟩).elim⟩

end Hilbert16.Interior.Scalar
