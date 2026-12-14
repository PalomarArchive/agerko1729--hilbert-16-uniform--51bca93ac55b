module

public import Hilbert16.Transfer.Matched.Anchor

@[expose] public section

/-! Extension of a radial approach through the contour correction. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {q₀ : Option ℂ} {ξ : ℂ} {e : Bool} {b C s : ℝ}
open Transfer.Sector.Root (Scene)

lemma ratio_diff (s : ℝ) (z w : ℂ) : Scene.ratio s z w=Complex.exp ((s:ℂ)*diff w z) := by
  rw [Scene.ratio,Transfer.Sector.power,Transfer.Sector.power,diff,mul_sub,Complex.exp_sub]

namespace Anchor
variable (h : Anchor e b q₀)
include h

lemma track (hb : 1 ≤ b) (hc : 0 < C) (hd : ‖ξ‖<width) :
    ∀ᶠ t in atTop,Admissible e C (ray q₀ ξ t) := by
  filter_upwards [h.data (ξ:=ξ),h.slow (ξ:=ξ),h.speed (ξ:=ξ) (200*C+1),eventually_gt_atTop (0:ℝ),
    Real.tendsto_exp_atTop.eventually_gt_atTop 2,(h.depth (ξ:=ξ)).eventually_gt_atTop (Real.exp 500)]
    with t ht hu hv hp hw hh
  let v := ray q₀ ξ t
  have hi := hb.trans_lt ht.1
  have hg : 0 < Real.exp t-1 := by linarith
  have hn : ‖L v‖ = (Real.exp t-1)*‖q v‖ := by
    unfold v; rw [L_ray,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  have hk : ‖L v‖ ≤ ‖Q v‖ := by
    rw [hn]; unfold v; rw [Q_ray,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr; linarith
  have hz := hh.trans_le (Complex.re_le_norm _)
  refine ⟨hc,ht.2.1,ht.2.2.1,?_,hi,?_,?_,?_,hd⟩
  · rw [re_ray,L_ray,im_mul]
    linarith [mul_lt_mul_of_pos_left ht.2.2.1 hg]
  · change ‖q v‖<‖L v‖
    rw [hn]; exact lt_mul_of_one_lt_left (by linarith : 0 < ‖q v‖) (by linarith)
  · exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hz)).mpr hz
  rw [pivot_re]
  have he := (Real.log_le_log ((Real.exp_pos _).trans hz) hk).trans hu
  linarith [mul_le_mul_of_nonneg_left he hc.le]

lemma readings : ∀ᶠ t in atTop,let v := ray q₀ ξ t
    diff (q v) (Q v) = (t:ℂ) ∧ ratio (q v) ξ (Q v)= ξ * (Real.exp (-t):ℂ) ∧
      Scene.ratio s (q v) (Q v) = (Real.exp (-s*t):ℂ) := by
  filter_upwards [h.data (ξ:=ξ)] with t ht
  let v := ray q₀ ξ t
  have hq : q v ≠ 0 := norm_pos_iff.mp (ht.2.1.trans_le (Complex.re_le_norm _))
  have hw : Q v=(Real.exp t:ℂ)*q v := Q_ray _
  have hd : diff (q v) (Q v)=(t:ℂ) := by
    rw [diff,hw,Complex.log_ofReal_mul (Real.exp_pos _) hq,Real.log_exp,add_sub_cancel_right]
  refine ⟨hd,?_,?_⟩
  · change ratio (q v) ξ (Q v)=_
    rw [ratio,hw,Real.exp_neg,Complex.ofReal_inv]
    field_simp
  change Scene.ratio s (q v) (Q v) = _
  rw [ratio_diff,show diff (Q v) (q v)= -diff (q v) (Q v) by unfold diff; ring,hd,Complex.ofReal_exp]
  congr 1; push_cast; ring

lemma offset_zero : Tendsto (fun t => let v:=ray q₀ ξ t; offset (q v) ξ (Q v)) atTop (𝓝 0) := by
  have h₀ := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).ofReal.const_mul ξ
  have h₁ := (recoil one_pos).ofReal.const_mul ξ
  simp only [Complex.ofReal_zero,mul_zero,neg_one_mul] at h₀ h₁
  have hh : Tendsto (fun t => let v:=ray q₀ ξ t; input (q v) ξ (Q v)) atTop (𝓝 0) := by
    refine (h₀.prodMk_nhds h₁).congr' ?_
    filter_upwards [h.readings (s:=1) (ξ:=ξ)] with t ht
    simp only [comp_apply,input,ht.1,ht.2.1,Complex.ofReal_mul,mul_assoc]
  have hk : (0 : Pair) ∈ closedBall 0 principal.r := mem_closedBall_self principal.pos.le
  have ht := (principal.hol 0 hk).continuousAt.tendsto.comp hh
  rw [principal.inner hk rfl] at ht
  exact ht

end Anchor
end Hilbert16.Interior.Contour

