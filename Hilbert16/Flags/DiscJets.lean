module

public import Hilbert16.Flags.ScaledGradient

@[expose] public section

/-! Interior estimates for real derivatives of approximately
holomorphic functions on shrinking discs. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {F : ℂ → ℂ} {z w : ℂ} {r M : ℝ}

lemma gradient_bound : ∃ D ≥ (1:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ 2*r → ContDiffAt ℝ 2 F w ∧ ‖F w‖ ≤ M ∧ jetNorm (dbar F) w ≤ 2*M) →
    ‖fderiv ℝ F z‖ ≤ D/r*M := by
  obtain ⟨C,hC,hg⟩ := gradient_disc
  refine ⟨1+2*C,by linarith,?_⟩
  intro F z r M hr h
  have h₀ := h z (by simp [hr.1.le])
  have hm := (norm_nonneg _).trans h₀.2.1
  let S := translate z r
  have ht : ‖fderiv ℝ (F ∘ S) 0‖ ≤ M + C*(2*M) := by
    refine hg fun w hw => ?_
    obtain ⟨h₁,h₂,h₃⟩ := h (S w) (by
      rw [dist_eq_norm,show S w-z = r • w by simp [S,translate],norm_smul,Real.norm_of_nonneg hr.1.le,mul_comm]
      exact mul_le_mul_of_nonneg_right hw.le hr.1.le)
    have hs : ContDiffAt ℝ 2 S w := by unfold S translate;fun_prop
    exact ⟨h₁.comp w hs,h₂,((translate_jet h₁ ⟨hr.1.le,hr.2⟩).trans
      (mul_le_mul_of_nonneg_left h₃ hr.1.le)).trans (mul_le_of_le_one_left (by positivity) hr.2)⟩
  have he : translate z r 0 = z := by simp [translate]
  have hd : DifferentiableAt ℝ F (translate z r 0) := he.symm ▸ h₀.1.differentiableAt (by norm_num)
  rw [show S = translate z r from rfl,translate_deriv hd,he,norm_smul,Real.norm_of_nonneg hr.1.le] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hr.1,mul_comm]
  exact ht.trans_eq (by ring)

structure DiscData (N : ℕ) (F : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop where
  smooth : ContDiffAt ℝ (N+1:ℕ) F z
  value : ‖F z‖ ≤ M
  defect : ∀ k ≤ N,‖iteratedFDeriv ℝ k (dbar F) z‖ ≤ M

variable {N : ℕ}

lemma DiscData.lower (h : DiscData (N+1) F z M) :
    ContDiffAt ℝ 2 F z ∧ ‖F z‖ ≤ M ∧ jetNorm (dbar F) z ≤ 2*M := by
  refine ⟨h.smooth.of_le (by exact_mod_cast (show 2 ≤ N+1+1 by omega)),h.value,?_⟩
  rw [jetNorm,← norm_iteratedFDeriv_one,← norm_iteratedFDeriv_zero (𝕜:=ℝ),two_mul]
  exact add_le_add (h.defect 0 (by omega)) (h.defect 1 (by omega))

lemma DiscData.direction {K : ℝ} (h : DiscData (N+1) F z M) (hg : ‖fderiv ℝ F z‖ ≤ K) (hm : M ≤ K) (v : ℂ) :
    DiscData N (CauchyGreen.direction v F) z (K*‖v‖) := by
  have hs : ContDiffAt ℝ ((N+1:ℕ)+1) F z := by simpa only [Nat.cast_add,Nat.cast_one] using h.smooth
  refine ⟨direction_contDiffAt hs v,((fderiv ℝ F z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)),fun j hj => ?_⟩
  have ha := h.lower.1
  have he : dbar (CauchyGreen.direction v F) =ᶠ[𝓝 z] CauchyGreen.direction v (dbar F) :=
    (ha.eventually (by norm_num)).mono fun _ h => dbar_direction h v
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  have hu := norm_iteratedFDeriv_clm_apply_const (c:=v) (n:=j)
    ((dbar_contDiffAt hs).fderiv_right (m:=N) (by simp)) (by exact_mod_cast hj)
  rw [norm_iteratedFDeriv_fderiv,mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right ((h.defect (j+1) (by omega)).trans hm) (norm_nonneg _))

theorem disc_derivatives : ∃ D ≥ (1:ℝ),∀ (k : ℕ) {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ 2*k*r → DiscData k F w M) →
    ‖iteratedFDeriv ℝ k F z‖ ≤ (D/r)^k*M := by
  obtain ⟨D,hD,hg⟩ := gradient_bound
  refine ⟨D,hD,fun k => ?_⟩
  induction k with
  | zero =>
    intro F z r M hr h
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact (h z (by simp)).value
  | succ k ih =>
    intro F z r M hr h
    have hr' := hr.1
    have h₀ := h z (by rw [dist_self];positivity)
    have hm := (norm_nonneg _).trans h₀.value
    have hd : 1 ≤ D/r := (one_le_div hr').mpr (hr.2.trans hD)
    have hv (v : ℂ) : ‖iteratedFDeriv ℝ k (direction v F) z‖ ≤ (D/r)^(k+1)*M*‖v‖ := by
      rw [pow_succ,mul_assoc ((D/r)^k),mul_assoc ((D/r)^k)]
      refine ih hr fun w hw => ?_
      have he (u : ℂ) (hu : dist u w ≤ 2*r) : DiscData (k+1) F u M := by
        refine h u ((dist_triangle _ w _).trans ?_)
        push_cast
        linarith only [hw,hu]
      exact (he w (by simp [hr'.le])).direction (hg hr fun u hu => (he u hu).lower)
        (le_mul_of_one_le_left hm hd) v
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [← direction_apply (h₀.smooth.of_le (by push_cast;exact le_add_of_nonneg_right zero_le_one)) u v]
    exact (((iteratedFDeriv ℝ k (direction v F) z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hv v) (by positivity))).trans_eq (by ring)

end Hilbert16.Flags.DiscEstimate


