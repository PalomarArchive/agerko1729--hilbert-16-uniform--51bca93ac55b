module

public import Hilbert16.Realization.Blend

@[expose] public section

/-! The cutoff derivative has polynomial growth in the real
logarithm and is subexponential in the isolation scale. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Complex CauchyGreen

lemma margin_deriv (hz : z ∈ D.sector i) (w : ℂ) :
    fderiv ℝ (D.margin i) z w =
      L.rate a b i z.re * (-Real.sin (L.path a b i z).im * (fderiv ℝ (L.path a b i) z w).im) +
      L.cosine a b i z * (_root_.deriv (L.rate a b i) z.re * w.re) := by
  have hd := (((D.shape i).rate _ hz.1).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have ht := imCLM.hasFDerivAt.comp z ((D.smooth hz).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hd.mul ht.cos).fderiv
  change fderiv ℝ (D.margin i) z = _ at h
  rw [h]
  rfl

lemma margin_deriv_le (hz : z ∈ D.sector i) {w : ℂ} (hw : ‖w‖ = 1) :
    |fderiv ℝ (D.margin i) z w| ≤ 3 * L.realPath a b i z.re^4 := by
  let x := L.realPath a b i z.re
  let d := L.rate a b i z.re
  have hx : 1 ≤ x := le_trans (by norm_num) (D.rates _ _ hz.1).large
  have hd : 0 < d := D.rate_pos _ hz.1
  have hu : d ≤ x^2 := (D.logRate i).upper_sq hz.1
  have ha : |_root_.deriv (L.rate a b i) z.re| ≤ x^2 := by
    refine ((D.rates i _ hz.1).acceleration).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : |(fderiv ℝ (L.path a b i) z w).im| ≤ 2 * d := by
    refine (abs_im_le_norm _).trans ?_
    exact (D.motion _).derivative _ (D.strip_mem hz) _ hw
  rw [D.margin_deriv hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (D.rate_pos _ hz.1)]
  have hs := Real.abs_sin_le_one (L.path a b i z).im
  have hc : |L.cosine a b i z| ≤ 1 := Real.abs_cos_le_one _
  have hr := (abs_re_le_norm w).trans_eq hw
  calc
    _ ≤ x^2 * (1 * (2*x^2)) + 1 * (x^2 * 1) := by
      have := he.trans (mul_le_mul_of_nonneg_left hu two_pos.le)
      gcongr
    _ ≤ 3*x^4 := by nlinarith only [one_le_pow₀ hx (n := 2),sq_nonneg (x^2-1)]

lemma blend_deriv (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) (w : ℂ) :
    fderiv ℝ (D.blend i ε) z w =
      (_root_.deriv (ramp ε) (D.margin i z) * fderiv ℝ (D.margin i) z w : ℝ) := by
  have hm := (D.margin_smooth (D.core_sector i he hz)).differentiableAt one_ne_zero
  have hr := (ramp_smooth ε).differentiable one_ne_zero (D.margin i z)
  have h := (ofRealCLM.hasFDerivAt.comp z (hr.hasDerivAt.comp_hasFDerivAt z hm.hasFDerivAt)).fderiv
  change fderiv ℝ (fun w => (ramp ε (D.margin i w):ℂ)) z = _ at h
  rw [(D.blend_formula he hz hu).fderiv_eq,h]
  rfl

lemma blend_deriv_of (i) (he : ε ∈ Ioc (0:ℝ) 1) {R : ℝ}
    (hR : R ∈ upperBounds ((fun x => |_root_.deriv (ramp ε) x|) '' Icc 0 2))
    (hz : z ∈ L.goodCollar a b i ε) (hu : -B < z.re) :
    ‖dbar (D.blend i ε) z‖ ≤ max 0 R * 3 * L.realPath a b i z.re ^ 4 := by
  let C := max 0 R * 3
  have hC : 0 ≤ C := by unfold C; positivity
  change _ ≤ C * _
  by_cases hm : z ∈ D.core i ε
  swap
  · rw [dbar_congr (D.blend_zero he hm),show dbar 0 z = 0 from dbar_eq_zero (differentiableAt_const _),norm_zero]
    positivity
  have ht : D.margin i z ∈ Icc (0:ℝ) 2 := by
    unfold margin
    constructor <;> linarith [hz.2.2.1,hz.2.2.2,he.1,he.2]
  have hi := (hR (mem_image_of_mem _ ht)).trans (le_max_right 0 R)
  have hd (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ (D.blend i ε) z w‖ ≤ C * L.realPath a b i z.re ^ 4 := by
    rw [D.blend_deriv he hm hu,norm_real,Real.norm_eq_abs,abs_mul]
    change _ ≤ max 0 R * 3 * _
    rw [mul_assoc]
    exact mul_le_mul hi (D.margin_deriv_le (D.core_sector i he hm) hw) (abs_nonneg _) (le_max_left _ _)
  have hh := norm_add_le (fderiv ℝ (D.blend i ε) z 1) (I * fderiv ℝ (D.blend i ε) z I)
  rw [norm_mul,norm_I,one_mul] at hh
  unfold dbar
  rw [norm_div,norm_ofNat]
  linarith [hd _ norm_one,hd _ norm_I]

lemma blend_deriv_le (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ C ≥ 0, ∀ z ∈ L.goodCollar a b i ε, -B < z.re →
      ‖dbar (D.blend i ε) z‖ ≤ C * L.realPath a b i z.re ^ 4 := by
  have hc := ((ramp_smooth ε).continuous_deriv le_rfl).abs
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image hc.continuousOn
  exact ⟨max 0 R * 3,by positivity,fun _ hz hu => D.blend_deriv_of i he hR hz hu⟩

lemma blend_cost (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Subexponential (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re)
      (dbar (D.blend i ε)) := by
  obtain ⟨C,hC,hD⟩ := D.blend_deriv_le i he
  let O := L.goodCollar a b i ε
  have h₁ := ((PointRate.grows (D.rates i)).comp (far_re O)).eventually (Defects.poly_exp C 6 one_pos)
  intro c hc
  have h₂ := ((junction_tendsto (D.rates i)).comp (far_re O)).eventually (Defects.poly_exp 1 1 hc)
  refine ⟨0,?_⟩
  filter_upwards [h₁,h₂,far_mem O,(far_re O).eventually_gt_atTop (-B)] with z h₁ h₂ hz hu
  simp only [Function.comp_apply,one_mul,pow_one] at h₁ h₂
  simp only [neg_mul,sub_neg_eq_add,zero_add]
  refine (hD _ hz hu).trans (le_trans ?_ h₂)
  unfold junctionWeight
  rw [le_div_iff₀ (D.rate_pos _ hu.le)]
  calc
    _ ≤ C * L.realPath a b i z.re^4 * L.realPath a b i z.re^2 :=
      mul_le_mul_of_nonneg_left ((D.logRate i).upper_sq hu.le) (by positivity)
    _ = C * L.realPath a b i z.re^6 := by ring
    _ ≤ _ := h₁

end Hilbert16.Flags.Layout.TestPath
