module

public import Hilbert16.Elimination.Drop

@[expose] public section

/-!
# Uniform value bounds for a divided equation (§8.89)

Only an upper bound on the coefficient mass is needed here.
The derivative centre and the evaluation point may both move.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {s : Filter ι} {m : ℕ}

theorem value_bound {b : ℕ → ℝ} {g u M : ℝ}
    (h : mass m b ≤ M) : |value m g b u| ≤ |g*u^m/m.factorial| + max 1 M * size m u := by
  apply (abs_add_le _ _).trans
  refine add_le_add le_rfl ?_
  rw [size,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [mul_div_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_right (bounded_coeff (Finset.mem_range.mp hj) h) (abs_nonneg _)

theorem Centre.bounded (D : Centre s m) {r : ι → ℝ} {u M : ℝ}
    (hu : Tendsto (fun i => D.w i / r i) s (𝓝 u))
    (hM : ∀ᶠ i in s, D.H i / r i^(2*m.factorial) ≤ M) :
    ∃ B, ∀ᶠ i in s, |D.field i / r i^m| ≤ B := by
  obtain ⟨a,b,ha,hb,he⟩ := D.expand
  let y i := D.w i / r i / a i
  have hy : Tendsto y s (𝓝 (u/D.g)) := hu.div ha D.hg
  have hz : Tendsto (fun i => size m (y i)) s (𝓝 (size m (u/D.g))) :=
    tendsto_finsetSum _ fun j _ => ((hy.pow j).div_const _).abs
  have hh := (((hb.mul (hy.pow m)).div_const (m.factorial:ℝ)).abs).add (hz.const_mul (max 1 M))
  let B := |D.g * (u/D.g)^m / m.factorial| + max 1 M * size m (u/D.g) + 1
  refine ⟨B,?_⟩
  filter_upwards [he,hM,hh.eventually (eventually_le_nhds (lt_add_one _))] with i hi hM hB
  rw [hi,value_rescale,div_right_comm]
  have hc : mass m (quotients m (D.c i) (r i)) ≤ M := by rw [mass_rescale]; exact hM
  exact (value_bound hc).trans hB

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ}

theorem Contact.divided_bound (C : Contact l f t m) {p : ι → P} {r u : ι → ℝ} {v M : ℝ}
    (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 v)) (hM : ∀ᶠ i in s, C.H (p i) / r i^(2*m.factorial) ≤ M) :
    ∃ B, ∀ᶠ i in s, |C.divided (p i) (r i) (u i)| ≤ B := by
  have h₁ : Tendsto (fun i => r i * u i) s (𝓝 0) := by simpa only [zero_mul] using hr.mul hu
  have h₂ := hp.prodMk h₁
  let D := C.along hp (C.chart.limit.comp h₂)
  have he : Tendsto (fun i => D.w i / r i) s (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [hn,h₂.eventually C.chart.large] with i hi hj
    change u i = vertical f (m-1) (C.chart.restore (p i,r i*u i)) / r i
    rw [C.chart.apply_restore hj,mul_div_cancel_left₀ _ hi]
  exact D.bounded he hM

/-- A relative perturbation of the denominator and an additive
perturbation of the numerator preserve the uniform bound. -/
theorem perturbed_bound {r w f g : ι → ℝ} {B : ℝ}
    (hw : Tendsto (fun i => w i / r i) s (𝓝 1))
    (he : Tendsto (fun i => (g i - f i) / r i^m) s (𝓝 0))
    (hf : ∀ᶠ i in s, |f i / r i^m| ≤ B) :
    ∃ M, ∀ᶠ i in s, |g i / w i^m| ≤ M := by
  have ht : Tendsto (fun i => |(w i / r i)⁻¹ ^ m|) s (𝓝 1) := by
    simpa only [inv_one,one_pow,abs_one] using ((hw.inv₀ one_ne_zero).pow m).abs
  refine ⟨(1+max B 0)*2,?_⟩
  filter_upwards [hf,hw.eventually_ne one_ne_zero,
    he.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),
    ht.eventually (eventually_le_nhds (by norm_num : (1:ℝ) < 2))] with i hi hn he ht
  obtain ⟨h₁,h₂⟩ := div_ne_zero_iff.mp hn
  have h : g i / w i^m = ((g i - f i) / r i^m + f i / r i^m) * (w i / r i)⁻¹ ^ m := by
    rw [← add_div,sub_add_cancel,inv_div,div_pow]
    field_simp
  rw [h,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add he (hi.trans (le_max_left _ _)))) ht
    (abs_nonneg _) (by positivity)

end Hilbert16.Elimination
