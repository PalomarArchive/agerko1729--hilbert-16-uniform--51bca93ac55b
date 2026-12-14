module

public import Hilbert16.Flags.QuadraticSlice

@[expose] public section

/-! Through two successive orders, a high-contact
perturbation enters a Taylor jet by linearization alone. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {F g : ℂ → ℂ} {k : ℕ}

lemma poly_divided (hF : AnalyticAt ℂ F a) (hg : AnalyticAt ℂ g a)
    (ht : Tendsto (fun z => (F z/(z-a)^k - g z)/(z-a)) (𝓝[≠] a) (𝓝 0)) (z : ℂ) :
    poly F a (k+2) z = (z-a)^k*(g a+(z-a)*deriv g a) := by
  have hp : Tendsto (fun z => F z/(z-a)^k) (𝓝[≠] a) (𝓝 (g a)) := by
    have hu := (ht.mul ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a |>.mono_left nhdsWithin_le_nhds)).add
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [zero_mul,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    rw [id_eq,div_mul_cancel₀ _ (sub_ne_zero.mpr hz),sub_add_cancel]
  obtain ⟨hv,he⟩ := quotient_contact hF hp
  have hz (u : ℂ) : poly F a k u = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [hv _ (Finset.mem_range.mp hj)]
  let f := rest F a k
  have hd : Tendsto (fun z => (f-g) z/(z-a)^1) (𝓝[≠] a) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z h
    have hh := remainder hF k z
    rw [hz,sub_zero] at hh
    rw [hh,Pi.sub_apply,pow_one,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
  have hf : AnalyticAt ℂ f a := rest_analytic hF k
  have hu := (quotient_contact (hf.sub hg) hd).2
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
    deriv_sub hf.differentiableAt hg.differentiableAt,sub_eq_zero] at hu
  have hh : iteratedDeriv (k+1) F a/((k+1).factorial:ℂ) = deriv g a := by
    rw [← rest_coeff hF,rest,iterate_succ_apply']
    exact (dslope_same _ _).trans hu
  rw [poly,Finset.sum_range_succ,Finset.sum_range_succ,← poly,hz,he,hh,pow_succ]
  ring

variable {H : ℂ × ℂ → ℂ}

theorem slice_polynomial (ha : AnalyticAt ℂ H (a,0)) (hg : AnalyticAt ℂ g a) (hk : 2 ≤ k) (z : ℂ) :
    poly (fun t => H (t,(t-a)^k*g t)-H (t,0)) a (k+2) z =
      (z-a)^k*(g a*slice H (a,0)+(z-a)*deriv (fun t => g t*slice H (t,0)) a) := by
  let V := fun t => (t-a)^k*g t
  let G := fun t => g t*slice H (t,0)
  have hV : AnalyticAt ℂ V a := ((analyticAt_id.sub analyticAt_const).pow k).mul hg
  have hz : V a = 0 := by simp [V,show k ≠ 0 by omega]
  have hG : AnalyticAt ℂ G a := hg.mul ((analytic_slice ha).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hA : AnalyticAt ℂ (fun t => H (t,V t)-H (t,0)) a :=
    (ha.comp_of_eq (analyticAt_id.prod hV) (by simp [hz])).sub (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  obtain ⟨K,_,hs⟩ := quadratic_slice ha
  have hv : Tendsto (fun t => (t,V t)) (𝓝[≠] a) (𝓝 (a,0)) := by
    rw [← hz];exact (tendsto_id.prodMk_nhds hV.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t => K*‖t-a‖^(k-1)*‖g t‖^2) (𝓝[≠] a) (𝓝 0) := by
    have h := ((((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).norm.pow (k-1)).const_mul K).mul (hg.continuousAt.tendsto.norm.pow 2)
    simp only [sub_self,norm_zero,zero_pow (by omega : k-1 ≠ 0),mul_zero,zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine poly_divided hA hG (squeeze_zero_norm' ?_ hu) z
  filter_upwards [eventually_mem_nhdsWithin,hv.eventually hs] with t ht hs
  have he := sub_ne_zero.mpr (show t ≠ a from ht)
  have hr : ((H (t,V t)-H (t,0))/(t-a)^k-G t)/(t-a) = (H (t,V t)-H (t,0)-V t*slice H (t,0))/(t-a)^(k+1) := by
    rw [pow_succ];unfold V G;field_simp
  rw [hr,norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr he) _)]
  refine hs.trans_eq ?_
  rw [show ‖V t‖=‖t-a‖^k*‖g t‖ by simp only [V,norm_mul,norm_pow]]
  have hd : ‖t-a‖^(k-1)*‖t-a‖^(k+1) = (‖t-a‖^k)^2 := by rw [← pow_add,← pow_mul];congr 1;omega
  rw [mul_pow,← hd];ring

end Hilbert16.Flags.DiscEstimate


