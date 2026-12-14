module

public import Hilbert16.CauchyGreen.ProxyLog
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Estimates for jets on open sets. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

variable {f g : ℂ → ℂ} {Ω D : Set ℂ} {z : ℂ} {n j : ℕ} {A B : ℝ}

lemma jet_comp (ho : IsOpen Ω) (hd : IsOpen D) (hm : MapsTo f Ω D) (hz : z ∈ Ω)
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g D) (hj : j ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f z‖ ≤ A ^ i)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (g ∘ f) z‖ ≤ (j.factorial : ℝ) * B * A ^ j := by
  rw [← iteratedFDerivWithin_of_isOpen j ho hz]
  refine norm_iteratedFDerivWithin_comp_le hg hf (by exact_mod_cast hj) hd.uniqueDiffOn
    ho.uniqueDiffOn hm hz ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hd (hm hz)]
    exact hb i hi
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen i ho hz]
    exact ha i hi hi'

/-- For positive derivative orders, a small factor multiplying every derivative
of the inner function persists through composition. -/
lemma jet_comp_small (ho : IsOpen Ω) (hd : IsOpen D) (hm : MapsTo f Ω D) (hz : z ∈ Ω)
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g D) (hj : j ≤ n) (hj' : 0 < j)
    {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ 1) (hA : 1 ≤ A)
    (ha : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f z‖ ≤ U * A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (g ∘ f) z‖ ≤ (j.factorial : ℝ) * B * (U * A ^ j) := by
  let t := U ^ (j : ℝ)⁻¹
  have ht : 0 ≤ t := Real.rpow_nonneg hu _
  have ht' : t ≤ 1 := Real.rpow_le_one hu hu' (by positivity)
  have he : t ^ j = U := Real.rpow_inv_natCast_pow hu hj'.ne'
  rw [← he, ← mul_pow]
  apply jet_comp ho hd hm hz hf hg hj _ hb
  intro i hi hi'
  rw [mul_pow]
  refine (ha i hi hi').trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · rw [← he]
    exact pow_le_pow_of_le_one ht ht' hi'
  · simpa using pow_le_pow_right₀ hA hi

lemma jet_mul (ho : IsOpen Ω) (hz : z ∈ Ω) (hf : ContDiffOn ℝ n f Ω)
    (hg : ContDiffOn ℝ n g Ω) (hj : j ≤ n)
    (ha : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) z‖ ≤ (2 : ℝ) ^ j * A * B := by
  have hA := (norm_nonneg _).trans (ha j le_rfl)
  have he := norm_iteratedFDerivWithin_mul_le hf hg ho.uniqueDiffOn hz (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j ho hz] at he
  refine he.trans ?_
  have hh : (2 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hh, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ho hz, iteratedFDerivWithin_of_isOpen (j - i) ho hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i h) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

lemma jet_compact_bound (ho : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ C := by
  let g := fun z => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f z‖
  have hg : ContinuousOn g K := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact fun z hz => ((hf.contDiffAt (ho.mem_nhds (hs hz))).continuousAt_iteratedFDeriv
      (by exact_mod_cast h)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg
  refine ⟨max 1 C, le_max_left _ _, fun z hz i hi => ?_⟩
  refine le_trans ?_ ((hC (mem_image_of_mem g hz)).trans (le_max_right _ _))
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

end Hilbert16.CauchyGreen
