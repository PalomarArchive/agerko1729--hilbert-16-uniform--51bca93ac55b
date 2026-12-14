module

public import Hilbert16.Transfer.Sector.LogCircle

@[expose] public section

/-! A logarithmic residue on the standard reading circle. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}

def linear (v z : ℂ) := 1-v/z

lemma linear_small (hv : ‖v‖ ≤ 1/8) (hz : z∈rim) : ‖linear v z-1‖ ≤ 1/4 := by
  rw [linear,sub_sub_cancel_left,norm_neg,norm_div,rim_norm hz]
  linarith

lemma linear_cont (hv : ‖v‖ ≤ 1/8) : ContinuousOn (fun z => Complex.log (linear v z)) rim := by
  intro z hz
  exact ((analyticAt_const.sub (analyticAt_const.div analyticAt_id (rim_ne hz))).clog
    (.inl (right ((linear_small hv hz).trans_lt (by norm_num))))).continuousAt.continuousWithinAt

lemma linear_integral (hv : ‖v‖ ≤ 1/8) :
    integral (fun z => Complex.log (linear v z)) = v := by
  have hv' : v ∈ ball (0:ℂ) (1/2) := mem_ball_zero_iff.mpr (by linarith)
  have hd (z : ℂ) (hz : z∈rim) : HasDerivAt (fun z => z * Complex.log (linear v z))
      (Complex.log (linear v z) + v*(z-v)⁻¹) z := by
    have hn := rim_ne hz
    have hm := sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hv')
    have hp : linear v z ∈ Complex.slitPlane := .inl (right ((linear_small hv hz).trans_lt (by norm_num)))
    have he := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_const z v).div (hasDerivAt_id' z) hn)
    refine ((hasDerivAt_id' z).mul (he.clog hp)).congr_deriv ?_
    simp only [linear,Pi.sub_apply,Pi.div_apply,one_mul]
    field_simp
    ring
  have hc : ContinuousOn (fun z : ℂ => v*(z-v)⁻¹) rim :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz =>
      sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hv')))
  have hi := circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=fun z => z * Complex.log (linear v z))
    (by norm_num : (0:ℝ) ≤ 1/2) (fun z hz => (hd z hz).hasDerivWithinAt)
  rw [circleIntegral.integral_add ((linear_cont hv).circleIntegrable (by norm_num)) (hc.circleIntegrable (by norm_num)),
    circleIntegral.integral_const_mul,circleIntegral.integral_sub_inv_of_mem_ball hv'] at hi
  unfold integral
  rw [eq_neg_of_add_eq_zero_left hi]
  field_simp

end Hilbert16.Transfer.Sector.LogCircle
