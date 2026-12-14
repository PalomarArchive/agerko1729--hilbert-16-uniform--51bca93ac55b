module

public import Hilbert16.Elimination.Newton
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Inversion with radii that are powers of a small parameter (§8.3)

The perturbed map only needs a bound on the difference of its first
derivative from that of the original map. The centre of the image
ball moves with the perturbed map.
-/

noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Elimination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {x : E} {A : E →L[ℝ] E} {σ M B ε : ℝ}

/-- Stability of the Newton ball under a perturbation of the derivative. -/
theorem newton_of_perturbation (hp : 0 < σ) (hi : Injective A)
    (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E) (hA : ‖A‖ ≤ M)
    (hB : 0 ≤ B)
    (hf : ∀ y ∈ closedBall x σ, ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ B)
    (hg : ∀ y ∈ closedBall x σ, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ ε)
    (hsmall : M * (B * σ + ε) ≤ 1/2) : Newton g A x σ := by
  have hd (y) (hy : y ∈ closedBall x σ) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf y hy).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb (y) (hy : y ∈ closedBall x σ) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (hf y hy).2
  refine ⟨hp,hi,fun y hy => (hg y hy).1,fun y hy => ?_⟩
  have h₁ := (convex_closedBall x σ).norm_image_sub_le_of_norm_fderiv_le hd hb hy
    (mem_closedBall_self hp.le)
  have h₂ : ‖x-y‖ ≤ σ := by rw [← dist_eq_norm,dist_comm]; exact hy
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hB)
  have h₄ : ‖fderiv ℝ f x - fderiv ℝ g y‖ ≤ B*σ + ε := by
    have hh := dist_triangle (fderiv ℝ f x) (fderiv ℝ f y) (fderiv ℝ g y)
    rw [dist_comm (fderiv ℝ f y)] at hh
    simp only [dist_eq_norm] at hh
    exact hh.trans (add_le_add h₃ (hg y hy).2)
  rw [← hinv,← ContinuousLinearMap.comp_sub]
  exact (A.opNorm_comp_le _).trans ((mul_le_mul hA h₄ (norm_nonneg _) ((norm_nonneg _).trans hA)).trans hsmall)

/-- One concrete choice of the relative domain radius, made before
the parameter or the approximation accuracy is chosen. -/
def radiusFactor (C c₀ : ℝ) := min (c₀/2) (1/(4*C^2))

theorem radiusFactor_pos {C c₀ : ℝ} (hC : 0 < C) (h₀ : 0 < c₀) : 0 < radiusFactor C c₀ :=
  lt_min (half_pos h₀) (by positivity)

variable {C c₀ a b c r N : ℝ}

theorem newton_power (hr : 0 < r) (hr' : r ≤ 1) (hC : 0 < C) (h₀ : 0 < c₀)
    (ha : a ≤ N) (hb : b+c ≤ N)
    (hi : Injective A) (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E)
    (hA : ‖A‖ ≤ C*r^(-c))
    (hf : ∀ y ∈ ball x (c₀*r^a), ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ C*r^(-b))
    (hg : ∀ y ∈ ball x (c₀*r^a), DifferentiableAt ℝ g y ∧
      ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^c / (4*C)) :
    Newton g A x (radiusFactor C c₀ * r^N) := by
  let η := radiusFactor C c₀
  have hη : 0 < η := radiusFactor_pos hC h₀
  have hs : closedBall x (η*r^N) ⊆ ball x (c₀*r^a) := by
    apply closedBall_subset_ball
    have hu : η < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self h₀)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr' ha) hη.le).trans_lt
      (mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hr _))
  have hp : 0 < η*r^N := mul_pos hη (Real.rpow_pos_of_pos hr _)
  refine newton_of_perturbation hp hi hinv hA (by positivity) (fun _ h => hf _ (hs h))
    (fun _ h => hg _ (hs h)) ?_
  have hd : r^N ≤ r^b*r^c := by
    rw [← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr' hb
  have he : η * (4*C^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  calc
    _ ≤ C*r^(-c)*(C*r^(-b)*(η*(r^b*r^c)) + r^c/(4*C)) := by gcongr
    _ = C^2*η + 1/4 := by rw [Real.rpow_neg hr.le,Real.rpow_neg hr.le]; field_simp
    _ ≤ _ := by linarith

/-- Image radius and linear estimate for the inverse, for either the
original or the perturbed map. -/
theorem Newton.power_solution [CompleteSpace E] {η : ℝ} {p : E}
    (h : Newton g A x (η*r^N)) (hr : 0 < r) (hC : 0 < C) (hA : ‖A‖ ≤ C*r^(-c))
    (hp : p ∈ ball (g x) (η/(2*C)*r^(N+c))) :
    ∃ y ∈ ball x (η*r^N), g y = p ∧ dist y x ≤ 2*C*r^(-c)*dist p (g x) := by
  have hh : ‖A (p-g x)‖ ≤ C*r^(-c)*dist p (g x) := by
    rw [dist_eq_norm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h₁ : C*r^(-c)*dist p (g x) < η*r^N/2 := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (mem_ball.mp hp) (by positivity : 0 < C*r^(-c)))
    rw [Real.rpow_add hr,Real.rpow_neg hr.le]
    field_simp
  obtain ⟨y,hy,hg,hd⟩ := h.solve (hh.trans_lt h₁)
  exact ⟨y,hy,hg,by linarith⟩

end Hilbert16.Elimination
