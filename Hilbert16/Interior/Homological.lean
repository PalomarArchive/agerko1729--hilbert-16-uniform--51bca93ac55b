module

public import Hilbert16.Interior.Resummation

@[expose] public section

/-!
# Analytic homological decomposition at integer weights
(Construction 12.24(c))

Except on the resonant weight, division by the shifted
integer weight is uniformly bounded. Both the divided
series and its diagonal derivative converge locally.
-/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology NNReal ENNReal

noncomputable section

def res (m i : ℤ) : ℝ := if m+i = 0 then 1 else 0

def divide (m i : ℤ) : ℝ := ((m+i:ℤ):ℝ)⁻¹

theorem res_bound (m i : ℤ) : |res m i| ≤ 1 := by unfold res; split <;> norm_num

theorem divide_bound (m i : ℤ) : |divide m i| ≤ 1 := by
  unfold divide
  by_cases h : m+i = 0
  · simp [h]
  have h₁ : 1 ≤ |((m+i:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ h₁

theorem res_tangent (m i : ℤ) : tangent (res m) i = -(m:ℝ)*res m i := by
  unfold tangent res
  split
  · rename_i h
    have he : (m:ℝ)+i = 0 := by exact_mod_cast h
    linarith
  simp

theorem divide_tangent (m i : ℤ) : tangent (divide m) i = 1-(m:ℝ)*divide m i-res m i := by
  by_cases h : m+i = 0
  · simp [tangent,divide,res,h]
  have he : (m:ℝ)+i ≠ 0 := by exact_mod_cast h
  simp only [tangent,divide,res,h,↓reduceIte,Int.cast_add,sub_zero]
  field_simp
  ring

theorem res_tangent_bound (m i : ℤ) : |tangent (res m) i| ≤ |(m:ℝ)| := by
  rw [res_tangent,abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (res_bound _ _)

theorem divide_tangent_bound (m i : ℤ) : |tangent (divide m) i| ≤ 1+|(m:ℝ)| + 1 := by
  rw [divide_tangent]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (res_bound _ _))
  rw [abs_one,abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (divide_bound _ _))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ} (D : Diagonal X n) (p : FPS X) (m : ℤ)

theorem res_piece (x : X) (k : ℕ) :
    D.series p (tangent (res m)) k (fun _ => x) =
      -(m:ℝ)*D.series p (res m) k (fun _ => x) := by
  simp only [series,sum_apply,smul_apply,smul_eq_mul,res_tangent,Finset.mul_sum,mul_assoc]

theorem divide_piece (x : X) (k : ℕ) :
    D.series p (tangent (divide m)) k (fun _ => x) =
      p k (fun _ => x) - (m:ℝ)*D.series p (divide m) k (fun _ => x) -
        D.series p (res m) k (fun _ => x) := by
  rw [D.split p k x]
  simp only [series,sum_apply,smul_apply,smul_eq_mul,divide_tangent,sub_mul,one_mul,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem divide_origin : (D.series p (divide 0)).sum 0 = 0 := by
  have h (k) : D.series p (divide 0) k (fun _ => 0) = 0 := by
    cases k
    · simp [series,divide,weight]
    exact (D.series p (divide 0) _).map_coord_zero 0 rfl
  simp [FormalMultilinearSeries.sum,h]

theorem decompose {f : X → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ H R : X → ℝ, AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ R 0 ∧ (m = 0 → H 0 = 0) ∧
      ∀ᶠ x in 𝓝 0, f x = (m:ℝ)*H x + fderiv ℝ H x (D.velocity x) + R x ∧
        (m:ℝ)*R x + fderiv ℝ R x (D.velocity x) = 0 := by
  obtain ⟨p,hp⟩ := hf
  let u := D.series p (divide m)
  let v := D.series p (res m)
  have hu : 0 < u.radius := D.radius_pos hp.radius_pos (divide_bound m)
  have hv : 0 < v.radius := D.radius_pos hp.radius_pos (res_bound m)
  refine ⟨u.sum,v.sum,sum_analytic hu,sum_analytic hv,?_,?_⟩
  · rintro rfl
    exact D.divide_origin p
  filter_upwards [hp.eventually_hasSum,(u.hasFPowerSeriesOnBall hu).eventually_hasSum,
    (v.hasFPowerSeriesOnBall hv).eventually_hasSum,D.derivative hp.radius_pos (divide_bound m)
    (divide_tangent_bound m),D.derivative hp.radius_pos (res_bound m) (res_tangent_bound m)]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [zero_add] at h₁ h₂ h₃
  have hs := ((h₁.sub (h₂.mul_left (m:ℝ))).sub h₃).tsum_eq
  have hr := (h₃.mul_left (-(m:ℝ))).tsum_eq
  change fderiv ℝ u.sum x (D.velocity x) = ∑' k, D.series p (tangent (divide m)) k (fun _ => x) at h₄
  change fderiv ℝ v.sum x (D.velocity x) = ∑' k, D.series p (tangent (res m)) k (fun _ => x) at h₅
  simp_rw [D.divide_piece] at h₄
  simp_rw [D.res_piece] at h₅
  exact ⟨by linarith [h₄.trans hs],by linarith [h₅.trans hr]⟩

end
end Hilbert16.Interior.Diagonal
