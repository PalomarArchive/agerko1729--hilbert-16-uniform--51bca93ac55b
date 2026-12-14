module

public import Hilbert16.Maximum.Bounded

@[expose] public section

/-! A quadratic multiplier cancels a polynomial loss in
inverse height on circles centered on the real axis. -/

noncomputable section
namespace Hilbert16.Maximum
open Metric Complex CauchyGreen Set Filter Topology
variable {u R : ℝ} {z : ℂ}

def quadratic (u R : ℝ) (w : ℂ) := (w-(u:ℂ))^2 - (R:ℂ)^2

lemma sphere_quadratic (hz : z ∈ sphere (u:ℂ) R) : ‖quadratic u R z‖ = 2*R * |z.im| := by
  have ht : ‖z-(u:ℂ)‖ = R := by simpa [dist_eq_norm] using hz
  have he : quadratic u R z = (z-u)*((2:ℂ)*I*z.im) := by
    have hh : (z-u)*starRingEnd ℂ (z-u) = (R:ℂ)^2 := by
      rw [mul_conj,normSq_eq_norm_sq,ht,ofReal_pow]
    unfold quadratic
    rw [← hh,pow_two,← mul_sub]
    congr 1
    apply Complex.ext <;> simp
    ring
  rw [he,norm_mul,ht,norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs]
  norm_num; ring

lemma lower_quadratic (R : ℝ) (z : ℂ) : R^2 ≤ ‖quadratic z.re R z‖ := by
  have he : quadratic z.re R z = (-z.im^2-R^2:ℝ) := by
    unfold quadratic
    rw [show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm,mul_pow,I_sq]
    push_cast; ring
  rw [he,norm_real,Real.norm_eq_abs]
  linarith [neg_le_abs (-z.im^2-R^2),sq_nonneg z.im]

lemma upper_quadratic (hR : R ≤ 1) (hz : z ∈ closedBall (u:ℂ) R) : ‖quadratic u R z‖ ≤ 2 := by
  have ht : ‖z-(u:ℂ)‖ ≤ R := by simpa [dist_eq_norm] using hz
  have hp := (norm_nonneg _).trans ht
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_pow,norm_real,Real.norm_of_nonneg hp]
  linarith [pow_le_one₀ (norm_nonneg _) (ht.trans hR) (n := 2),pow_le_one₀ hp hR (n := 2)]

def discLoss := 6*correctionConstant*Real.exp 2

lemma discLoss_pos : 0 ≤ discLoss := by unfold discLoss; have := correctionConstant_nonneg; positivity

theorem remove_height {G : ℂ → ℂ} {C : ℝ} (hp : 0 < R) (hr : R ≤ 1)
    (hg : ∀ w ∈ closedBall (z.re:ℂ) R, ContDiffAt ℝ 1 G w ∧ ‖dbar G w‖ ≤ 1)
    (N : ℕ) (hf : ∀ w ∈ sphere (z.re:ℂ) R, |w.im|^N * ‖G w‖ ≤ C) (hz : |z.im| ≤ R) :
    (R^2)^N * ‖G z‖ ≤ 2^N * (C + discLoss) := by
  let u := z.re
  let W := fun w => quadratic u R w ^ N
  let F := W * G
  let Ω := ball (u:ℂ) R
  have ha (w) : AnalyticAt ℂ W w := by unfold W quadratic; fun_prop
  have hh (w) (hw : w ∈ closedBall (u:ℂ) R) : ContDiffAt ℝ 1 F w :=
    ((ha w).restrictScalars.contDiffAt).mul (hg _ hw).1
  have hb (w : ℂ) (hw : w ∈ Ω) : u-1 < w.re ∧ w.re < u+1 ∧ |w.im| < 1 := by
    have ht : ‖w-(u:ℂ)‖ < 1 := (by simpa only [Ω,mem_ball,dist_eq_norm] using hw : ‖w-(u:ℂ)‖ < R).trans_le hr
    have ht' := (abs_re_le_norm _).trans_lt ht
    rw [sub_re,ofReal_re,abs_lt] at ht'
    exact ⟨by linarith [ht'.1],by linarith [ht'.2],by simpa using (abs_im_le_norm _).trans_lt ht⟩
  have hzc : z ∈ closure Ω := by
    rw [show closure Ω=closedBall (z.re:ℂ) R from closure_ball _ hp.ne',mem_closedBall,dist_eq_norm,
      show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
    simpa using hz
  have hd := bounded_corrected (Ω := Ω) (G := F) (W := fun _ => 0) (M := 2^N*Real.exp (u+1)) (w := 2)
    (C := 2^N*C) (b := u-1) isBounded_ball isOpen_ball (by norm_num)
    (fun w hw => ⟨(hb w hw).1,by linarith [(hb w hw).2.2]⟩)
    ⟨differentiableOn_const _,continuousOn_const⟩
    (fun w hw => (hh _ (ball_subset_closedBall hw)).contDiffWithinAt)
    (fun w hw => (hh _ (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt)
    (by positivity) (by
      intro w hw
      have ho := ball_subset_closedBall hw
      have h₁ := (ha w).differentiableAt
      have h₂ := (hg w ho).1.differentiableAt one_ne_zero
      change Real.exp 0 * ‖dbar (fun v => W v * G v) w‖ ≤ _
      rw [Real.exp_zero,one_mul,dbar_mul (h₁.restrictScalars ℝ) h₂,dbar_eq_zero h₁,
        mul_zero,add_zero,norm_mul]
      simp only [W,norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (upper_quadratic hr ho) _) (hg w ho).2
        (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc,← Real.exp_add]
      gcongr
      exact Real.one_le_exp_iff.mpr (by linarith [(hb w hw).2.1])) (by
      intro w hw
      have ht := frontier_ball_subset_sphere hw
      simp only [zero_re,neg_zero,Real.exp_zero,mul_one,F,Pi.mul_apply,norm_mul,W,norm_pow,sphere_quadratic ht,mul_pow]
      rw [mul_assoc]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hr)) (hf w ht)
        (by positivity) (by positivity)) hzc
  simp only [zero_re,neg_zero,Real.exp_zero,mul_one,F,Pi.mul_apply,norm_mul,W,norm_pow] at hd
  refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg R) (lower_quadratic R z) N)
    (norm_nonneg _)).trans hd).trans_eq ?_
  unfold discLoss
  rw [show Real.exp 2 = Real.exp (u+1)*Real.exp (-(u-1)) by rw [← Real.exp_add]; congr 1; ring]
  ring

end Hilbert16.Maximum

