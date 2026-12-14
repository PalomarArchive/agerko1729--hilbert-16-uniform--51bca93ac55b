module

public import Hilbert16.Transfer.Matched.Approach

@[expose] public section

/-! A common intermediate height for convergence independent of the flag. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {v : α → Site} {s t d γ C : ℝ}

structure Escapes (l : Filter α) (κ : α → ℝ) (v : α → Site) : Prop where
  depth : Tendsto (fun i => (L (v i)).re) l atTop
  slow : ∀ t>0,∀ᶠ i in l,Real.log ‖Q (v i)‖ ≤ t*(L (v i)).re
  large : ∃ c>0,∀ᶠ i in l,c*(L (v i)).re ≤ κ i

namespace Escapes
variable (D : Escapes l κ v)
include D

def base (w : Site) := max 1 (Real.log ‖Q w‖)
def height (w : Site) := Real.sqrt (base w*(L w).re)

lemma narrow (ht : 0 < t) : ∀ᶠ i in l,base (v i) ≤ t*(L (v i)).re := by
  filter_upwards [D.slow t ht,(D.depth.const_mul_atTop ht).eventually_ge_atTop 1] with i h₁ h₂
  exact max_le h₂ h₁

lemma tends : Tendsto (fun i => height (v i)) l atTop := by
  refine (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_ D.depth))
  filter_upwards [D.depth.eventually_ge_atTop 0] with i hi
  exact le_mul_of_one_le_left hi (le_max_left _ _)

lemma sep (ht : 0 < t) :
    ∀ᶠ i in l,base (v i) ≤ t*height (v i) ∧ height (v i) ≤ t*(L (v i)).re := by
  filter_upwards [D.narrow (sq_pos_of_pos ht),D.depth.eventually_ge_atTop 0] with i hi hu
  let a := base (v i)
  let b := (L (v i)).re
  let c := height (v i)
  have ha : 0 ≤ a := zero_le_one.trans (le_max_left _ _)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hh : c^2=a*b := Real.sq_sqrt (mul_nonneg ha hu)
  change a≤t*c ∧ c≤t*b
  constructor
  · apply (sq_le_sq₀ ha (mul_nonneg ht.le hc)).mp
    rw [mul_pow,hh]
    nlinarith only [mul_le_mul_of_nonneg_left hi ha]
  apply (sq_le_sq₀ hc (mul_nonneg ht.le hu)).mp
  rw [mul_pow,hh]
  nlinarith only [mul_le_mul_of_nonneg_right hi hu]

theorem approach : Approach l (fun i => height (v i)) κ v 1 := by
  refine ⟨D.tends,fun t ht => (D.sep ht).mono (fun i hi => (le_max_right _ _).trans hi.1),
    fun t ht => ?_,one_pos,(D.sep one_pos).mono fun _ h => by simpa using h.2⟩
  obtain ⟨c,hc,hf⟩ := D.large
  filter_upwards [D.sep (div_pos hc ht),hf] with i hi hu
  have hv := hi.2
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at hv
  exact (mul_comm _ _).le.trans (hv.trans hu)

end Escapes
end Hilbert16.Interior.Contour

