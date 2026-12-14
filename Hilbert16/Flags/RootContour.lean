module

public import Hilbert16.Flags.FamilyAverage
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! A scalar implicit value as a quotient of two Cauchy integrals. -/

noncomputable section
open Function Set Filter Topology Metric Complex
open scoped Classical
namespace Hilbert16.Transfer.RootContour
open CompactJet
variable {b w : ℂ} {R : ℝ}

def extend (f : C(sphere b R,ℂ)) (t : ℂ) := if h : t ∈ sphere b R then f ⟨t,h⟩ else 0

lemma extend_eq (f : C(sphere b R,ℂ)) {t} (ht : t ∈ sphere b R) : extend f t = f ⟨t,ht⟩ := dite_eq_left ht

lemma continuous_extend (f : C(sphere b R,ℂ)) : ContinuousOn (extend f) (sphere b R) :=
  continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun t => (extend_eq f t.property).symm)

def integral (b : ℂ) (R : ℝ) (f : ℂ → ℂ) : ℂ := (2*Real.pi*I : ℂ)⁻¹ • circleIntegral f b R

lemma congr (h : 0 ≤ R) {f g : ℂ → ℂ} (he : EqOn f g (sphere b R)) : integral b R f = integral b R g := by
  unfold integral
  rw [circleIntegral.integral_congr h he]

def contour (b : ℂ) (h : 0 ≤ R) : C(sphere b R,ℂ) →L[ℂ] ℂ :=
  let D : C(sphere b R,ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := integral b R (extend f)
      map_add' f g := by
        have he : EqOn (extend (f+g)) (fun t => extend f t + extend g t) (sphere b R) := by
          intro _ ht; simp [extend_eq _ ht]
        rw [congr h he,integral,circleIntegral.integral_add ((continuous_extend f).circleIntegrable h)
          ((continuous_extend g).circleIntegrable h),smul_add]
        rfl
      map_smul' c f := by
        have he : EqOn (extend (c • f)) (fun t => c • extend f t) (sphere b R) := by
          intro _ ht; simp [extend_eq _ ht]
        rw [congr h he,integral,circleIntegral.integral_smul,smul_comm]
        rfl }
  D.mkContinuous R (fun f => circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h
    (fun _ ht => by rw [extend_eq _ ht]; exact f.norm_coe_le_norm _))

lemma mean_eq (h : 0 ≤ R) {f : ℂ → ℂ} (hf : ContinuousOn f (sphere b R)) :
    CompactJet.mean (contour b h) f = integral b R f := by
  let v : C(sphere b R,ℂ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩
  rw [mean,pool_eq v (fun _ => rfl)]
  exact congr h fun _ ht => extend_eq v ht

lemma cauchy {H : ℂ → ℂ} (h : DifferentiableOn ℂ H (closedBall b R)) (hw : w ∈ ball b R) :
    integral b R (fun t => (t-w)⁻¹*H t) = H w :=
  (h.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

structure Simple (b : ℂ) (R : ℝ) (F : ℂ → ℂ) (w : ℂ) : Prop where
  mem : w ∈ ball b R
  analytic : AnalyticOnNhd ℂ F (closedBall b R)
  zero : F w = 0
  simple : deriv F w ≠ 0
  unique : ∀ t ∈ closedBall b R, F t = 0 → t = w

variable {H F : ℂ → ℂ} (h : Simple b R F w)
include h

lemma Simple.pos : 0 < R := dist_nonneg.trans_lt h.mem

lemma Simple.circle {t : ℂ} (ht : t ∈ sphere b R) : F t ≠ 0 := by
  intro he
  have hu := h.unique _ (sphere_subset_closedBall ht) he
  exact (mem_ball.mp h.mem).ne (hu ▸ ht)

theorem Simple.integrate (hh : DifferentiableOn ℂ H (closedBall b R)) :
    integral b R (fun t => H t / F t) = H w / deriv F w := by
  let g := dslope F w
  have he (t) : (t-w)*g t = F t := by simpa [h.zero] using sub_smul_dslope F w t
  have hn (t) (ht : t ∈ closedBall b R) : g t ≠ 0 := by
    intro hz
    have hf : F t = 0 := by rw [← he,hz,mul_zero]
    rw [h.unique _ ht hf,show g w = deriv F w from dslope_same _ _] at hz
    exact h.simple hz
  have hg := (differentiableOn_dslope (mem_of_superset (isOpen_ball.mem_nhds h.mem) ball_subset_closedBall)).mpr
    h.analytic.differentiableOn
  rw [← dslope_same F w]
  refine Eq.trans ?_ (cauchy (H := H / dslope F w) (hh.div hg hn) h.mem)
  apply congr h.pos.le
  intro t _
  change H t / F t = (t-w)⁻¹*(H t / g t)
  rw [← he,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
  ring

theorem Simple.mean (hh : AnalyticOnNhd ℂ H (closedBall b R)) :
    CompactJet.mean (contour b h.pos.le) (fun t => H t / F t) = H w / deriv F w := by
  rw [mean_eq h.pos.le]
  · exact h.integrate hh.differentiableOn
  exact (hh.continuousOn.mono sphere_subset_closedBall).div
    (h.analytic.continuousOn.mono sphere_subset_closedBall) (fun _ ht => h.circle ht)

theorem Simple.read (hh : AnalyticOnNhd ℂ H (closedBall b R)) :
    CompactJet.mean (contour b h.pos.le) (fun t => H t / F t) /
      CompactJet.mean (contour b h.pos.le) (fun t => 1 / F t) = H w := by
  rw [h.mean hh,h.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
  simp [h.simple]

end Hilbert16.Transfer.RootContour



