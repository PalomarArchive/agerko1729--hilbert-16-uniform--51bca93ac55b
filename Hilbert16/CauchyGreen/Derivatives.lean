module

public import Hilbert16.CauchyGreen.Strip

@[expose] public section

/-! Differentiation of the corrected function in Lemma 5.24. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {a : ℂ → E} {b w K L : ℝ}

omit [NormedSpace ℝ E] in
lemma correction_integrable (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hc : Continuous a) (z : ℂ) : Integrable (fun v : ℂ => v⁻¹ • a (z - v)) := by
  obtain ⟨d, hi, hb⟩ := exists_dominating hK ha z
  refine hi.mono' ?_ (.of_forall fun v => hb v z (mem_ball_self zero_lt_one))
  exact measurable_id.inv.aestronglyMeasurable.smul
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

lemma correction_continuous (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hc : Continuous a) : Continuous (correction a) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨d, hi, hb⟩ := exists_dominating hK ha z
  refine ContinuousAt.const_smul ?_ Real.pi⁻¹
  apply continuousAt_of_dominated (.of_forall fun x => (correction_integrable hK ha hc x).1)
    _ hi
  · filter_upwards with v
    fun_prop
  · filter_upwards [ball_mem_nhds z zero_lt_one] with x hx
    exact .of_forall fun v => hb v x hx

variable [SMulCommClass ℝ ℂ E]

/-- The integrands are dominated locally in the observation point, using a widened strip. -/
theorem hasFDerivAt_correction (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hL : 0 ≤ L) (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ L * envelope b w x)
    (hc : ContDiff ℝ 1 a) (z : ℂ) :
    HasFDerivAt (correction a) (correction (fderiv ℝ a) z) z := by
  obtain ⟨d, hi, hb⟩ := exists_dominating hL hd z
  have hf (x v : ℂ) : HasFDerivAt (fun y : ℂ => v⁻¹ • a (y - v)) (v⁻¹ • fderiv ℝ a (x - v)) x := by
    have h := ((hc.differentiable one_ne_zero (x - v)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const v)).const_smul v⁻¹
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x v : ℂ => v⁻¹ • a (x - v)) (F' := fun x v : ℂ => v⁻¹ • fderiv ℝ a (x - v))
    (ball_mem_nhds z zero_lt_one)
    (.of_forall fun x => (correction_integrable hK ha hc.continuous x).1)
    (correction_integrable hK ha hc.continuous z)
    (correction_integrable hL hd (hc.continuous_fderiv one_ne_zero) z).1
    (.of_forall hb) hi (.of_forall fun v x _ => hf x v)
  exact h.const_smul Real.pi⁻¹

/-- Bounds in operator norm imply the corresponding bounds on all unit directions.
No larger constant is introduced at any derivative order. -/
theorem correction_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V] {a : ℂ → V}
    (n : ℕ) (hw : 0 ≤ w) {M : ℕ → ℝ}
    (hM : ∀ j ≤ n, 0 ≤ M j) (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M j * envelope b w z) :
    ContDiff ℝ n (correction a) ∧ ∀ j ≤ n,
      (∀ z, ‖iteratedFDeriv ℝ j (correction a) z‖ ≤ (2 + w / Real.pi) * M j * Real.exp (-b)) ∧
      Tendsto (fun z => ‖iteratedFDeriv ℝ j (correction a) z‖) (comap Complex.re atTop) (𝓝 0) := by
  have hK := hM 0 (Nat.zero_le _)
  have h₀ : ∀ z, ‖a z‖ ≤ M 0 * envelope b w z := by
    simpa only [norm_iteratedFDeriv_zero] using ha 0 (Nat.zero_le _)
  have hh : (∀ z, ‖iteratedFDeriv ℝ 0 (correction a) z‖ ≤
      (2 + w / Real.pi) * M 0 * Real.exp (-b)) ∧
      Tendsto (fun z => ‖iteratedFDeriv ℝ 0 (correction a) z‖) (comap Complex.re atTop) (𝓝 0) := by
    simp only [norm_iteratedFDeriv_zero]
    exact ⟨correction_bound hw hK h₀, by simpa using (correction_tendsto hw hK h₀).norm⟩
  cases n with
  | zero =>
    refine ⟨contDiff_zero.mpr (correction_continuous hK h₀ hc.continuous), ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact hh
  | succ n =>
    have hc₁ : ContDiff ℝ 1 a := hc.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have h₁ : ∀ z, ‖fderiv ℝ a z‖ ≤ M 1 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_one] using ha 1 (by omega)
    have hd (z) := hasFDerivAt_correction hK h₀ (hM 1 (by omega)) h₁ hc₁ z
    have he : fderiv ℝ (correction a) = correction (fderiv ℝ a) := funext fun z => (hd z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hc ⊢
    obtain ⟨hs, hb⟩ := correction_derivatives n hw (a := fderiv ℝ a)
      (M := fun j => M (j + 1)) (fun j hj => hM _ (by omega)) hc.2.2 (by
        intro j hj z
        rw [norm_iteratedFDeriv_fderiv]
        exact ha _ (by omega) z)
    refine ⟨⟨fun z => (hd z).differentiableAt, by simp, he.symm ▸ hs⟩, ?_⟩
    rintro (_ | j) hj
    · exact hh
    · simpa only [← he, norm_iteratedFDeriv_fderiv] using hb j (by omega)
termination_by n

end Hilbert16.CauchyGreen
