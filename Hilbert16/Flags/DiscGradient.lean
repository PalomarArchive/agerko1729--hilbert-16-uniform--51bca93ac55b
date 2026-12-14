module

public import Hilbert16.CauchyGreen.Adjustment
public import Hilbert16.Flags.Drifting.Norm
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! A gradient estimate for approximately holomorphic fields
on a fixed disc. Symmetry about the real axis is unnecessary. -/

noncomputable section
open Function Filter Set Topology Complex Metric MeasureTheory
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen Maximum
variable {Ω D : Set ℂ} {n : ℕ} {F : ℂ → ℂ} {δ : ℝ}

private lemma correction_jet {b w K : ℝ} {χ : ℂ → ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ho : IsOpen Ω) (hd : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ (n + 1) F Ω) (hχ : ContDiff ℝ n χ)
    (hs : tsupport χ ⊆ Ω) (hone : ∀ z ∈ D, χ z = 1)
    (hb : ∀ z ∈ Ω, ∃ A B : ℝ, A * B ≤ K * Real.exp (-z.re) ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i χ z‖ ≤ A) ∧ (∀ i ≤ n, ‖iteratedFDeriv ℝ i (dbar F) z‖ ≤ B))
    (hδ : (2 + w / Real.pi) * (2 ^ n * K) * Real.exp (-b) ≤ δ) :
    DifferentiableOn ℂ (proxy χ F) D ∧ ContDiff ℝ n (correction (density χ F)) ∧
      ∀ j ≤ n,∀ z,‖iteratedFDeriv ℝ j (correction (density χ F)) z‖ ≤ δ := by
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
  exact ⟨hhol,hc,fun i hi z => ((hh i hi).1 z).trans hδ⟩

theorem gradient_disc : ∃ C > (0:ℝ),∀ {F : ℂ → ℂ} {M E : ℝ},
    (∀ w,‖w‖ < 2 → ContDiffAt ℝ 2 F w ∧ ‖F w‖ ≤ M ∧ jetNorm (dbar F) w ≤ E) →
    ‖fderiv ℝ F 0‖ ≤ M + C*E := by
  let b : ContDiffBump (0:ℂ) := ⟨5/4,3/2,by norm_num,by norm_num⟩
  let Ω := ball (0:ℂ) 2
  let D := ball (0:ℂ) (5/4)
  have hd : D ⊆ Ω := ball_subset_ball (by norm_num)
  have hs : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [b])
  have hχ : ContDiff ℝ 1 (b : ℂ → ℝ) := b.contDiff
  obtain ⟨m,hm⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    (hχ.continuous_fderiv one_ne_zero).continuousOn
  let A := max 1 m
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := (2+4/Real.pi)*2*A*Real.exp 2*Real.exp 2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  intro F M E h
  have he : 0 ≤ E := (jetNorm_nonneg _ _).trans (h 0 (by simp)).2.2
  have hh : ∀ z ∈ Ω,‖z‖ < 2 := fun _ hz => mem_ball_zero_iff.mp hz
  have hb : ∀ z ∈ Ω, -2 < z.re ∧ |z.im| < 4/2 := fun z hz =>
    ⟨(abs_lt.mp ((abs_re_le_norm _).trans_lt (hh z hz))).1,
      ((abs_im_le_norm _).trans_lt (hh z hz)).trans_eq (by norm_num)⟩
  have hF : ContDiffOn ℝ 2 F Ω := fun z hz => (h z (hh z hz)).1.contDiffWithinAt
  let K := A*E*Real.exp 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hCE : (2+4/Real.pi)*(2^1*K)*Real.exp (-(-2)) ≤ C*E := by
    rw [neg_neg]; unfold K C; exact le_of_eq (by ring)
  obtain ⟨hg,ha,ha'⟩ := correction_jet (n:=1) (w:=4) (b:= -2) (by norm_num) hK
    isOpen_ball isOpen_ball hd hb hF hχ hs (fun z hz => b.one_of_mem_closedBall (ball_subset_closedBall hz))
    (fun z hz => by
      refine ⟨A,E,?_,?_,fun j hj => (iterated_le_jetNorm _ _ _ hj).trans (h z (hh z hz)).2.2⟩
      · rw [show K*Real.exp (-z.re) = A*E*Real.exp (2-z.re) by rw [sub_eq_add_neg,Real.exp_add];unfold K;ring]
        refine le_mul_of_one_le_right (mul_nonneg hA.le he) (Real.one_le_exp_iff.mpr ?_)
        exact sub_nonneg.mpr ((re_le_norm z).trans (hh z hz).le)
      · intro j hj
        interval_cases j
        · rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg b.nonneg]
          exact b.le_one.trans (le_max_left _ _)
        rw [norm_iteratedFDeriv_one]
        exact (hm z (ball_subset_closedBall hz)).trans (le_max_right _ _)) hCE
  let g := proxy b F
  let e := correction (density b F)
  have h₁ (z : ℂ) (hz : z ∈ closedBall 0 1) : DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ M+C*E := by
    have hw : z ∈ D := closedBall_subset_ball (by norm_num) hz
    have h₀ : ‖e z‖ ≤ C*E := by simpa only [norm_iteratedFDeriv_zero] using ha' 0 (by norm_num) z
    exact ⟨hg.differentiableAt (isOpen_ball.mem_nhds hw),
      (norm_sub_le _ _).trans (add_le_add (h z (hh _ (hd hw))).2.1 h₀)⟩
  have h₂ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    ⟨fun x hx => (h₁ x (ball_subset_closedBall hx)).1.differentiableWithinAt,
     fun x hx => (h₁ x (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    (fun x hx => (h₁ x (sphere_subset_closedBall hx)).2)
  have h₃ := (h₁ 0 (mem_closedBall_self zero_le_one)).1
  have h₄ : ‖fderiv ℝ g 0‖ ≤ M+C*E := by
    rw [h₃.fderiv_restrictScalars ℝ,ContinuousLinearMap.norm_restrictScalars,← norm_deriv_eq_norm_fderiv]
    simpa using h₂
  have h₅ : ‖fderiv ℝ e 0‖ ≤ C*E := by simpa only [norm_iteratedFDeriv_one] using ha' 1 le_rfl 0
  rw [show F = g+e by ext z; simp [g,e,proxy],fderiv_add (h₃.restrictScalars ℝ) (ha.differentiable one_ne_zero 0)]
  exact (norm_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq (by ring))

end Hilbert16.Flags.DiscEstimate


