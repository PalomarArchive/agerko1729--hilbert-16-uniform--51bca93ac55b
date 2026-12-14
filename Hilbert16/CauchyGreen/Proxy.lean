module

public import Hilbert16.CauchyGreen
public import Hilbert16.CauchyGreen.Dir
public import Hilbert16.CauchyGreen.Distribution

@[expose] public section

/-! Holomorphic proxies with controlled errors (Lemma 5.24). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

/-- For order zero, even a measurable density suffices. -/
theorem measurable_correction {a : ℂ → ℂ} {b w K : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hm : AEStronglyMeasurable a)
    (ha : ∀ z, ‖a z‖ ≤ K * envelope b w z) :
    Continuous (correction a) ∧
      (∀ z, ‖correction a z‖ ≤ (2 + w / Real.pi) * K * Real.exp (-b)) ∧
      Tendsto (correction a) (comap Complex.re atTop) (𝓝 0) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
        (∫ z, correction a z * dbar f z) = -∫ z, a z * f z := by
  have hi := ((integrable_envelope b w).const_mul K).mono' hm (.of_forall ha)
  have hb (z : ℂ) : ‖a z‖ ≤ K * Real.exp (-b) :=
    (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  refine ⟨?_, correction_bound hw hK ha, correction_tendsto hw hK ha,
    fun _ hf hc => correction_weak_dbar hi hb hf hc⟩
  rw [show correction a = _ from funext (correction_eq a)]
  exact continuous_const.mul (transform_continuous hi hb)

def density (χ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := χ z • dbar F z

def proxy (χ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := F z - correction (density χ F) z

variable {Ω D : Set ℂ} {F : ℂ → ℂ} {χ : ℂ → ℝ}

/-- The extension by zero is automatic when the cutoff has support inside the domain. -/
theorem density_contDiff {n : ℕ} (ho : IsOpen Ω) (hf : ContDiffOn ℝ (n + 1) F Ω)
    (hc : ContDiff ℝ n χ) (hs : tsupport χ ⊆ Ω) : ContDiff ℝ n (density χ F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · have hd : ContDiffAt ℝ n (fderiv ℝ F) z :=
      (hf.contDiffAt (ho.mem_nhds (hs hz))).fderiv_right le_rfl
    have hh : ContDiffAt ℝ n (dbar F) z := by
      unfold dbar
      simp only [div_eq_mul_inv]
      fun_prop
    exact hc.contDiffAt.smul hh
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
  simp [density, hw]

theorem proxy_eq_of_holomorphic (ho : IsOpen Ω) (hf : DifferentiableOn ℂ F Ω)
    (hs : tsupport χ ⊆ Ω) : proxy χ F = F := by
  have hd (z : ℂ) : density χ F z = 0 := by
    by_cases h : χ z = 0
    · simp [density, h]
    rw [density, dbar_eq_zero (hf.differentiableAt (ho.mem_nhds (hs (subset_tsupport χ h)))),
      smul_zero]
  ext z
  simp only [proxy, correction, hd, smul_zero, integral_zero, sub_zero]

lemma dbar_reflected {z : ℂ} (h : DifferentiableAt ℝ F z)
    (h' : DifferentiableAt ℝ F (conjCLE z))
    (he : ∀ᶠ w in 𝓝 z, F (conjCLE w) = conjCLE (F w)) :
    dbar F (conjCLE z) = conjCLE (dbar F z) := by
  have H := (h'.hasFDerivAt.comp z conjCLE.hasFDerivAt).unique
    ((conjCLE.hasFDerivAt.comp z h.hasFDerivAt).congr_of_eventuallyEq he)
  have hi (v : ℂ) : fderiv ℝ F (conjCLE z) (conjCLE v) = conjCLE (fderiv ℝ F z v) :=
    DFunLike.congr_fun H v
  have h₁ := hi 1
  have h₂ := hi I
  simp only [conjCLE_apply, map_one, conj_I, map_neg] at h₁ h₂
  simp only [dbar, conjCLE_apply, map_div₀, map_add, map_mul, map_ofNat, conj_I, ← h₁, ← h₂]
  ring

theorem proxy_conj (ho : IsOpen Ω) (hf : DifferentiableOn ℝ F Ω) (hs : tsupport χ ⊆ Ω)
    (hχ : ∀ z, χ (conjCLE z) = χ z) (hF : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z)) :
    ∀ z ∈ Ω, proxy χ F (conjCLE z) = conjCLE (proxy χ F z) := by
  have ha (z : ℂ) : density χ F (conjCLE z) = conjCLE (density χ F z) := by
    rw [density, density, hχ, map_smul]
    by_cases h : χ z = 0
    · simp [h]
    have hz := ho.mem_nhds (hs (subset_tsupport χ h))
    have hz' := ho.mem_nhds (hs (subset_tsupport χ (show χ (conjCLE z) ≠ 0 by rwa [hχ])))
    have he : ∀ᶠ w in 𝓝 z, F (conjCLE w) = conjCLE (F w) := by
      filter_upwards [hz] with w hw using hF w hw
    rw [dbar_reflected (hf.differentiableAt hz) (hf.differentiableAt hz') he]
  intro z hz
  rw [proxy, proxy, map_sub, hF z hz, correction_conj ha]

/-- Lemma 5.24 for a supported cutoff. Here b is the left endpoint of the outer strip.
Each ordered coordinate derivative retains its own constant. -/
theorem proxy_estimates {b w : ℝ} (n : ℕ) (hw : 0 ≤ w)
    (ho : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ 1 F Ω) (hs : tsupport χ ⊆ Ω) (hχ : ∀ z ∈ D, χ z = 1)
    {M : (j : ℕ) → (Fin j → Fin 2) → ℝ} (hM : ∀ j ≤ n, ∀ u, 0 ≤ M j u)
    (hc : ContDiff ℝ n (density χ F))
    (ha : ∀ j ≤ n, ∀ u z, z ∈ Ω →
      ‖iteratedFDeriv ℝ j (density χ F) z (coord ∘ u)‖ ≤ M j u * Real.exp (-z.re)) :
    DifferentiableOn ℂ (proxy χ F) D ∧ ContDiff ℝ n (F - proxy χ F) ∧ ∀ j ≤ n, ∀ u,
      (∀ z, ‖iteratedFDeriv ℝ j (F - proxy χ F) z (coord ∘ u)‖ ≤
        (2 + w / Real.pi) * M j u * Real.exp (-b)) ∧
      Tendsto (fun z => iteratedFDeriv ℝ j (F - proxy χ F) z (coord ∘ u))
        (comap Complex.re atTop) (𝓝 0) := by
  have he : F - proxy χ F = correction (density χ F) := by ext z; simp [proxy]
  rw [he]
  have h (j : ℕ) (hj : j ≤ n) (u : Fin j → Fin 2) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (density χ F) z (coord ∘ u)‖ ≤ M j u * envelope b w z := by
    by_cases hz : z ∈ Ω
    · rw [envelope_eq (hΩ z hz).1 (hΩ z hz).2]
      exact ha j hj u z hz
    have hh : iteratedFDeriv ℝ j (density χ F) z = 0 := by
      by_contra hn
      exact hz (hs (tsupport_smul_subset_left χ (dbar F) (support_iteratedFDeriv_subset j hn)))
    rw [hh, zero_apply, norm_zero]
    exact mul_nonneg (hM j hj u) (envelope_nonneg _ _ _)
  refine ⟨?_, correction_partials n hw hM hc h⟩
  let K := M 0 Fin.elim0
  have hK : 0 ≤ K := hM 0 (Nat.zero_le _) _
  have h₀ : ∀ z, ‖density χ F z‖ ≤ K * envelope b w z := by
    simpa only [iteratedFDeriv_zero_apply] using h 0 (Nat.zero_le _) Fin.elim0
  have hi := ((integrable_envelope b w).const_mul K).mono' hc.continuous.aestronglyMeasurable
    (.of_forall h₀)
  have hb (z : ℂ) : ‖density χ F z‖ ≤ K * Real.exp (-b) :=
    (h₀ _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  unfold proxy
  simp_rw [correction_eq]
  apply corrected_differentiableOn ho (hf.mono hD) hi hb
  intro z hz
  rw [density, hχ z hz, one_smul]

end Hilbert16.CauchyGreen
