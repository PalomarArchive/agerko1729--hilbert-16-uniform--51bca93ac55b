module

public import Hilbert16.Flags.TrialLinearity
public import Hilbert16.Flags.SliceContact

@[expose] public section

/-! Through the two orders affected by interpolation the
Taylor response is the transverse slope up to one mixed term. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
namespace Hilbert16.Flags.Gaussian
open DiscEstimate
variable {z t : ℂ} {k : ℕ} {H : ℂ × ℂ → ℂ}

def response (H : ℂ × ℂ → ℂ) (z t : ℂ) (k : ℕ) := fun w =>
  H (w,amend 0 k z.re (weights k (z.im,t)) w)-H (w,0)

theorem response_poly (hH : AnalyticAt ℂ H (↑z.re,0)) (hk : 2 ≤ k) (ht : z.im = 0 → t = 0) :
    poly (response H z t k) z.re (k+2) z =
      t * Complex.exp ((z-(z.re:ℂ))^2) * slice H (z.re,0) +
        (z-(z.re:ℂ))^(k+1) * (weights k (z.im,t)).1 * _root_.deriv (fun u => slice H (u,0)) (z.re:ℂ) := by
  let a := weights k (z.im,t)
  let u := (z.re:ℂ)
  have he : (z-u)^k*(a.1+(z-u)*a.2) = t*Complex.exp ((z-u)^2) := by
    have hv : amend 0 k z.re a z = t := by
      by_cases h : z.im = 0
      · have hu : z = u := Complex.ext rfl (by simpa [u] using h)
        rw [ht h,amend_factor,show (z-(z.re:ℂ)) = 0 from sub_eq_zero.mpr hu,zero_pow (by omega),zero_mul]
      simpa only [point_re_im] using amend_value k z.re h t
    rw [amend_factor,coreFactor,← mul_assoc,Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at hv
    exact hv
  have hs : AnalyticAt ℂ (fun w => slice H (w,0)) u := (analytic_slice hH).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd := (coreFactor_deriv u a).mul hs.differentiableAt.hasDerivAt
  rw [coreFactor_base] at hd
  have hh := slice_polynomial hH (coreFactor_analytic u a u) hk z
  have hf : response H z t k = (fun w => H (w,(w-u)^k*coreFactor u a w)-H (w,0)) := by
    funext w;rw [response,amend_factor]
  rw [hf,hh,← he,coreFactor_base,pow_succ]
  rw [show _root_.deriv (fun w => coreFactor u a w*slice H (w,0)) u = _ from hd.deriv]
  unfold u a
  ring

variable {β : Type} {m : Filter β} {Z T : β → ℂ} {Q : β → ℂ × ℂ → ℂ} {c : ℂ} {R : ℝ}

theorem response_linear (hk : 2 ≤ k) (hz : Tendsto (im ∘ Z) m (𝓝 0))
    (ht : ∀ᶠ x in m,‖T x‖ ≤ R*|(Z x).im|^(k+2))
    (hH : ∀ᶠ x in m,AnalyticAt ℂ (Q x) (↑(Z x).re,0))
    (hv : Tendsto (fun x => slice (Q x) (↑(Z x).re,0)) m (𝓝 c))
    (hd : Tendsto (fun x => _root_.deriv (fun u => slice (Q x) (u,0)) (↑(Z x).re:ℂ)) m (𝓝 0)) :
    (fun x => poly (response (Q x) (Z x) (T x) k) (Z x).re (k+2) (Z x)-T x*c)
      =o[m] (fun x => |(Z x).im|^(k+2)) := by
  let U := fun x => Z x - (↑(Z x).re:ℂ)
  let W := fun x => weights k ((Z x).im,T x)
  let g := fun x => |(Z x).im|^(k+2)
  have hU : Tendsto U m (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [U,vertical_norm,comp_apply,abs_zero] using hz.abs
  have hT : T =O[m] g := IsBigO.of_bound R (by simpa [g] using ht)
  have hW : (fun x => U x^(k+1)*(↑(W x).1:ℂ)) =O[m] g := by
    refine IsBigO.of_bound R ?_
    filter_upwards [ht,hz.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x ht hs
    simp only [norm_mul,norm_pow,U,vertical_norm,norm_real,g,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    by_cases h : (Z x).im = 0
    · simp [h]
    have he : ‖W x‖ ≤ R*|(Z x).im| := by
      have hx := weights_error k 1 h hs (by simpa only [show 1+(k+1)=k+2 by omega] using ht)
      simpa only [pow_one] using hx
    calc
      _ ≤ |(Z x).im|^(k+1) * (R*|(Z x).im|) := mul_le_mul_of_nonneg_left ((norm_fst_le _).trans he) (by positivity)
      _ = _ := by rw [pow_succ _ (k+1)];ring
  have h₁ := (((hU.pow 2).cexp.mul hv).sub_const c)
  simp only [zero_pow two_ne_zero,Complex.exp_zero,one_mul,sub_self] at h₁
  have hp := (hT.mul_isLittleO ((isLittleO_one_iff ℝ).mpr h₁)).add
    (hW.mul_isLittleO ((isLittleO_one_iff ℝ).mpr hd))
  refine hp.congr' ?_ (.of_forall fun _ => mul_one _)
  filter_upwards [ht,hH] with x ht hH
  have hh (h : (Z x).im = 0) : T x=0 := by simpa [h] using ht
  rw [response_poly hH hk hh]
  unfold U W
  ring

end Hilbert16.Flags.Gaussian


