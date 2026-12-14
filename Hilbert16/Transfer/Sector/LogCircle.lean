module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! A fixed logarithmic contour for recovering an approximate
scalar root. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}

abbrev rim := sphere (0:ℂ) (1/2)
def integral (f : ℂ → ℂ) := -((2*Real.pi*Complex.I:ℂ)⁻¹ * circleIntegral f 0 (1/2))

lemma rim_norm (hz : z ∈ rim) : ‖z‖=1/2 := mem_sphere_zero_iff_norm.mp hz
lemma rim_ne (hz : z ∈ rim) : z ≠ 0 := norm_pos_iff.mp (by linarith [rim_norm hz])
lemma eq (h : EqOn f g rim) : integral f = integral g := by
  unfold integral; rw [circleIntegral.integral_congr (by norm_num) h]
lemma add (hf : ContinuousOn f rim) (hg : ContinuousOn g rim) :
    integral (fun z => f z+g z)=integral f + integral g := by
  unfold integral
  rw [circleIntegral.integral_add (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))]
  ring
lemma sub (hf : ContinuousOn f rim) (hg : ContinuousOn g rim) :
    integral (fun z => f z-g z)=integral f - integral g := by
  unfold integral
  rw [circleIntegral.integral_sub (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))]
  ring
lemma mul (a : ℂ) (f : ℂ → ℂ) : integral (fun z => a*f z)=a*integral f := by
  unfold integral; rw [circleIntegral.integral_const_mul]; ring
lemma bound (h : ∀ z∈rim,‖f z‖ ≤ B) : ‖integral f‖ ≤ (1/2)*B := by
  rw [integral,norm_neg]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num) h

lemma right (hz : ‖z-1‖ < 1) : 0 < z.re := by
  have he := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hz)).1
  simp only [Complex.sub_re,Complex.one_re] at he
  linarith

lemma log_product (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    Complex.log (x*y) = Complex.log x+Complex.log y := by
  have hp (t : ℂ) (ht : ‖t-1‖<1) := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (right ht)))
  exact Complex.log_mul (Complex.slitPlane_ne_zero (.inl (right hx))) (Complex.slitPlane_ne_zero (.inl (right hy)))
    ⟨by linarith [(hp x hx).1,(hp y hy).1],by linarith [(hp x hx).2,(hp y hy).2]⟩

lemma lipschitz (hx : ‖x-1‖ ≤ 1/2) (hy : ‖y-1‖ ≤ 1/2) :
    ‖Complex.log x-Complex.log y‖ ≤ 2*‖x-y‖ := by
  have hu (t : ℂ) (ht : t∈closedBall 1 (1/2)) : 0<t.re ∧ 1/2 ≤ ‖t‖ := by
    rw [mem_closedBall,dist_eq_norm] at ht
    have he := norm_sub_norm_le 1 t
    rw [norm_one,norm_sub_rev] at he
    exact ⟨right (by linarith),by linarith⟩
  refine (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (Complex.hasDerivAt_log (.inl (hu t ht).1)).differentiableAt)
    ?_ (by rwa [mem_closedBall,dist_eq_norm]) (by rwa [mem_closedBall,dist_eq_norm])
  intro t ht
  rw [(Complex.hasDerivAt_log (.inl (hu t ht).1)).deriv,norm_inv]
  have he := (hu t ht).2
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

end Hilbert16.Transfer.Sector.LogCircle
