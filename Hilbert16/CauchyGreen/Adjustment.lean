module

public import Hilbert16.CauchyGreen.Proxy
public import Hilbert16.CauchyGreen.Mixed
public import Hilbert16.CauchyGreen.Cutoff

@[expose] public section

/-! Construction of the holomorphic adjustments for §5.25 from cutoff and defect jets. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Maximum

/-- An additive holomorphic correction with a fixed budget of derivatives. -/
structure Adjustment (Ω D : Set ℂ) (n : ℕ) (F : ℂ → ℂ) (δ : ℝ) where
  error : ℂ → ℂ
  smooth : ContDiff ℝ n error
  bound : ∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i error z‖ ≤ δ
  decay : ∀ i ≤ n, Tendsto (fun z => ‖iteratedFDeriv ℝ i error z‖) (comap Complex.re atTop) (𝓝 0)
  hol : DifferentiableOn ℂ (F + error) D
  symmetric : ∀ z ∈ Ω, (F + error) (conjCLE z) = conjCLE ((F + error) z)

variable {Ω D : Set ℂ} {n : ℕ} {F : ℂ → ℂ} {δ : ℝ}

namespace Adjustment

def func (P : Adjustment Ω D n F δ) : ℂ → ℂ := F + P.error

lemma small (P : Adjustment Ω D n F δ) (z : ℂ) : ‖P.error z‖ ≤ δ := by
  simpa only [norm_iteratedFDeriv_zero] using P.bound 0 (Nat.zero_le _) z

lemma vertical_small (P : Adjustment Ω D n F δ) (hn : 1 ≤ n) (z : ℂ) :
    ‖fderiv ℝ P.error z I‖ ≤ δ := by
  have h := (fderiv ℝ P.error z).le_opNorm I
  rw [norm_I, mul_one] at h
  exact h.trans (by simpa only [norm_iteratedFDeriv_one] using P.bound 1 hn z)

lemma re_error (P : Adjustment Ω D n F δ) (z : ℂ) : |(P.func z).re - (F z).re| ≤ δ := by
  rw [← sub_re, func, Pi.add_apply, add_sub_cancel_left]
  exact (abs_re_le_norm _).trans (P.small z)

def ofHolomorphic (hδ : 0 ≤ δ) (hf : DifferentiableOn ℂ F D)
    (hs : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z)) : Adjustment Ω D n F δ where
  error := 0
  smooth := contDiff_const
  bound := by intro i _ z; simpa using hδ
  decay := by intro i _; simp; exact tendsto_const_nhds
  hol := by simpa using hf
  symmetric := by simpa using hs

end Adjustment

/-- The jet products absorb growth along the strip. In the manuscript they are
estimated separately on each defect support. -/
theorem adjustment_of_defects {b w K : ℝ} {χ : ℂ → ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ho : IsOpen Ω) (hd : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ (n + 1) F Ω) (hχ : ContDiff ℝ n χ)
    (hs : tsupport χ ⊆ Ω) (hone : ∀ z ∈ D, χ z = 1)
    (hsχ : ∀ z, χ (conjCLE z) = χ z) (hsF : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z))
    (hb : ∀ z ∈ Ω, ∃ A B : ℝ, A * B ≤ K * Real.exp (-z.re) ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i χ z‖ ≤ A) ∧ (∀ i ≤ n, ‖iteratedFDeriv ℝ i (dbar F) z‖ ≤ B))
    (hδ : (2 + w / Real.pi) * (2 ^ n * K) * Real.exp (-b) ≤ δ) :
    ∃ P : Adjustment Ω D n F δ, P.func = proxy χ F := by
  have h₁ : ContDiffOn ℝ 1 F Ω := hf.of_le (le_add_of_nonneg_left (by positivity))
  have hdF : ContDiffOn ℝ n (dbar F) Ω := fun z hz =>
    (dbar_contDiffAt (hf.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt
  have ha := density_contDiff ho hf hχ hs
  have hM : 0 ≤ 2 ^ n * K := by positivity
  have hbound (j : ℕ) (hj : j ≤ n) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (density χ F) z‖ ≤ (2 ^ n * K) * envelope b w z := by
    by_cases hz : z ∈ Ω
    · obtain ⟨A, B, hAB, hA, hB⟩ := hb z hz
      rw [envelope_eq (hΩ z hz).1 (hΩ z hz).2]
      calc
        _ ≤ 2 ^ j * A * B := jet_smul_real ho hz hχ.contDiffOn hdF hj
          (fun i hi => hA i (hi.trans hj)) (fun i hi => hB i (hi.trans hj))
        _ ≤ 2 ^ j * (K * Real.exp (-z.re)) := by rw [mul_assoc]; gcongr
        _ ≤ _ := by rw [mul_assoc]; gcongr; norm_num
    have hh : iteratedFDeriv ℝ j (density χ F) z = 0 := by
      by_contra hn
      exact hz (hs (tsupport_smul_subset_left χ (dbar F) (support_iteratedFDeriv_subset j hn)))
    rw [hh, norm_zero]
    exact mul_nonneg hM (envelope_nonneg _ _ _)
  have h₀ : ∀ z, ‖density χ F z‖ ≤ (2 ^ n * K) * envelope b w z := by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 (Nat.zero_le _)
  have hi := ((integrable_envelope b w).const_mul _).mono' ha.continuous.aestronglyMeasurable
    (.of_forall h₀)
  have hsup (z : ℂ) : ‖density χ F z‖ ≤ (2 ^ n * K) * Real.exp (-b) :=
    (h₀ _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hM)
  have hhol : DifferentiableOn ℂ (proxy χ F) D := by
    unfold proxy
    simp_rw [correction_eq]
    apply corrected_differentiableOn hd (h₁.mono hD) hi hsup
    intro z hz
    rw [density, hone z hz, one_smul]
  obtain ⟨hc, hh⟩ := correction_derivatives (M := fun _ => 2 ^ n * K) n hw (fun _ _ => hM) ha hbound
  let e := -correction (density χ F)
  have he : F + e = proxy χ F := by ext; simp [e, proxy, sub_eq_add_neg]
  have henorm (i : ℕ) (hi : i ≤ n) (z : ℂ) :
      ‖iteratedFDeriv ℝ i e z‖ = ‖iteratedFDeriv ℝ i (correction (density χ F)) z‖ := by
    rw [show e = (-1 : ℝ) • correction (density χ F) by simp [e],
      iteratedFDeriv_const_smul_apply (hc.of_le (by exact_mod_cast hi)).contDiffAt, norm_smul]
    simp
  let P : Adjustment Ω D n F δ := {
    error := e
    smooth := hc.neg
    bound := fun i hi z => (henorm i hi z).trans_le (((hh i hi).1 z).trans hδ)
    decay := by intro i hi; simp_rw [henorm i hi]; exact (hh i hi).2
    hol := he.symm ▸ hhol
    symmetric := he.symm ▸ proxy_conj ho (h₁.differentiableOn one_ne_zero) hs hsχ hsF }
  exact ⟨P, he⟩

end Hilbert16.CauchyGreen
