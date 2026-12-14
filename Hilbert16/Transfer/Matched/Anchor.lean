module

public import Hilbert16.Transfer.Matched.Focus

@[expose] public section

/-! Radial approach within the common domain of the two
lateral sectors, with either fixed or divergent inner position. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {q₀ : Option ℂ} {ξ : ℂ} {e : Bool} {b C s : ℝ}

def Anchor (e : Bool) (b : ℝ) (q₀ : Option ℂ) :=
  ∀ w,q₀=some w → b<‖w‖ ∧ 0<w.re ∧ -w.re/250 < im e w

def ray (q₀ : Option ℂ) (ξ : ℂ) (t : ℝ) : Site :=
  let w := q₀.getD (Real.exp t)
  (w,↑(Real.exp t-1)*w,ξ)
def level (q₀ : Option ℂ) (ξ : ℂ) (t : ℝ) := ‖Q (ray q₀ ξ t)‖

lemma q_ray (t : ℝ) : q (ray q₀ ξ t) = q₀.getD (Real.exp t) := rfl
lemma L_ray (t : ℝ) : L (ray q₀ ξ t) = ↑(Real.exp t-1)*q (ray q₀ ξ t) := rfl
lemma Q_ray (t : ℝ) : Q (ray q₀ ξ t) = (Real.exp t : ℂ)*q (ray q₀ ξ t) := by
  rw [Q,L_ray,Complex.ofReal_sub,Complex.ofReal_one]; ring
lemma re_ray (t : ℝ) : (L (ray q₀ ξ t)).re = (Real.exp t-1)*(q (ray q₀ ξ t)).re := by
  rw [L_ray,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma recoil (hs : 0<s) : Tendsto (fun t : ℝ => Real.exp (-s*t)*t) atTop (𝓝 0) := by
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hs)).div_const s
  simp only [zero_div,comp_def,id_eq,pow_one] at hh
  refine hh.congr' (.of_forall (fun t => ?_))
  dsimp only; rw [neg_mul]; field_simp

namespace Anchor
variable (h : Anchor e b q₀)
include h

lemma data : ∀ᶠ t in atTop,let w := q (ray q₀ ξ t)
    b < ‖w‖ ∧ 0<w.re ∧ -w.re/250 < im e w ∧ Real.log ‖w‖ ≤ t := by
  cases q₀ with
  | some w =>
    have hh := h w rfl
    exact (eventually_ge_atTop (Real.log ‖w‖)).mono (fun t ht => ⟨hh.1,hh.2.1,hh.2.2,ht⟩)
  | none =>
    filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop b] with t ht
    change b<‖(Real.exp t:ℂ)‖ ∧ _
    simp [q_ray,Complex.norm_real,abs_of_pos,im,ht,Real.exp_pos,-Complex.ofReal_exp]
    linarith [Real.exp_pos t]

lemma start : ∃ c>0,∀ᶠ t in atTop,c ≤ (q (ray q₀ ξ t)).re := by
  cases q₀ with
  | some w => exact ⟨w.re,(h w rfl).2.1,.of_forall fun _ => le_rfl⟩
  | none => exact ⟨1,one_pos,Real.tendsto_exp_atTop.eventually_ge_atTop 1⟩

lemma speed (u : ℝ) : ∀ᶠ t in atTop,u*t ≤ (L (ray q₀ ξ t)).re := by
  obtain ⟨c,hc,hb⟩ := h.start (ξ:=ξ)
  have hu : Tendsto (fun t : ℝ => u*(Real.exp (-t)*t)) atTop (𝓝 0) := by
    simpa using (recoil one_pos).const_mul u
  filter_upwards [hb,hu.eventually_le_const (half_pos hc),Real.tendsto_exp_atTop.eventually_ge_atTop 2] with t ht hk hv
  rw [Real.exp_neg,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)] at hk
  rw [re_ray]
  linarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ Real.exp t-1),mul_le_mul_of_nonneg_left hv hc.le]

lemma depth : Tendsto (fun t => (L (ray q₀ ξ t)).re) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  exact (h.speed 1).mono fun _ ht => (one_mul _).symm.le.trans ht

lemma slow : ∀ᶠ t in atTop,Real.log ‖Q (ray q₀ ξ t)‖ ≤ 2*t := by
  filter_upwards [h.data (ξ:=ξ)] with t ht
  have hp := ht.2.1.trans_le (Complex.re_le_norm _)
  rw [Q_ray,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_ne_zero _) hp.ne',Real.log_exp]
  linarith [ht.2.2.2]

theorem escapes : Escapes atTop (level q₀ ξ) (ray q₀ ξ) := by
  refine ⟨h.depth,fun u hu => ?_,1,one_pos,?_⟩
  · filter_upwards [h.slow (ξ:=ξ),h.speed (ξ:=ξ) (2/u)] with t ht hu'
    rw [div_mul_eq_mul_div,div_le_iff₀ hu] at hu'
    linarith
  filter_upwards [h.data (ξ:=ξ)] with t ht
  rw [one_mul,level,Q]
  exact (by simp only [Complex.add_re]; linarith [ht.2.1] : (L (ray q₀ ξ t)).re ≤
    (q (ray q₀ ξ t)+L (ray q₀ ξ t)).re).trans (Complex.re_le_norm _)

end Anchor
end Hilbert16.Interior.Contour

