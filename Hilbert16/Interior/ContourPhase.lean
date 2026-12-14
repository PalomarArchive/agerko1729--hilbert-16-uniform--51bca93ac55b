module

public import Hilbert16.Interior.ContourLeg
public import Hilbert16.Interior.ContourLateral
public import Hilbert16.Transfer.One.Rates

@[expose] public section

/-! # Stability of the lateral domains under small relative displacements -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {w z : ℂ} {ρ b : ℝ}

theorem sign_im (z : ℂ) : 0 ≤ im (decide (0 ≤ z.im)) z := by
  by_cases h : 0 ≤ z.im
  · simp [im,h]
  simp [im,h,le_of_not_ge h]

theorem direction_of_near (hw : 0 < w.re) (hz : 0 ≤ im e z) (h : ‖w-z‖ ≤ ‖z‖/1000) :
    -w.re/250 < im e w := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hw,← abs_im e] at hn
  have hp := neg_le_of_abs_le ((im_le e _).trans h)
  rw [im_sub] at hp
  have hs := norm_sub_norm_le z w
  rw [norm_sub_rev] at hs
  rcases le_total 0 (im e w) with hv|hv
  · linarith
  rw [abs_of_nonpos hv] at hn
  linarith

theorem sector_of_near (hr : 0 ≤ z.re) (hi : 0 ≤ im e z) (h : ‖w-z‖ ≤ ‖z‖/20)
    (hb : 4*max 1 b < ‖z‖) : w ∈ (Transfer.Sector.half e b).region := by
  have hs := norm_sub_norm_le z w
  rw [norm_sub_rev] at hs
  have h₁ := neg_le_of_abs_le ((im_le e _).trans h)
  rw [im_sub] at h₁
  have h₂ := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at h₂
  apply enter <;> linarith [norm_nonneg z]

variable {X : Type*} {l : Filter X} {f g : X → ℂ} {s : X → Bool}

theorem compare_relative (hp : 0 < ρ) (h : Tendsto (fun x => f x/g x) l (𝓝 (ρ:ℂ))) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x in l,‖f x-(ρ:ℂ)*g x‖ ≤ d * (ρ*‖g x‖) := by
  have hm := h.eventually (ball_mem_nhds (ρ:ℂ) (mul_pos hd hp))
  have he := h.eventually_ne (b₂:=(0:ℂ)) (by simpa using hp.ne')
  filter_upwards [hm,he] with x hm he
  have hg : g x ≠ 0 := fun hz => he (by rw [hz,div_zero])
  rw [dist_eq_norm] at hm
  have ht := mul_le_mul_of_nonneg_right hm.le (norm_nonneg (g x))
  rwa [← norm_mul,sub_mul,div_mul_cancel₀ _ hg,mul_assoc] at ht

theorem aligned (hp : 0 < ρ) (h : Tendsto (fun x => f x/g x) l (𝓝 (ρ:ℂ)))
    (he : ∀ᶠ x in l,0 ≤ im (s x) (g x)) (hu : ∀ᶠ x in l,0 < (f x).re) :
    ∀ᶠ x in l,-(f x).re/250 < im (s x) (f x) := by
  filter_upwards [compare_relative hp h (by norm_num : (0:ℝ) < 1/1000),he,hu] with x hx he hu
  refine direction_of_near (z:=(ρ:ℂ)*g x) hu (by rw [im_mul]; exact mul_nonneg hp.le he) ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  linarith

variable {v : X → Site} {C : ℝ}
theorem domain (hc : 0 < C) (h : Transfer.One.Domain l (L ∘ v))
    (hq : ∀ᶠ x in l,0 < (q (v x)).re ∧ -(q (v x)).re/250 < im (s x) (q (v x)) ∧ 1 < ‖q (v x)‖)
    (hl : ∀ᶠ x in l,-(L (v x)).re/250 < im (s x) (L (v x)))
    (hs : Tendsto (fun x => q (v x)/L (v x)) l (𝓝 0)) (hd : ∀ᶠ x in l, ‖δ (v x)‖<width) :
    ∀ᶠ x in l, Admissible (s x) C (v x) := by
  filter_upwards [hq,hl,hd,hs.eventually (ball_mem_nhds _ one_pos),
    h.large.eventually_gt_atTop (Real.exp 500),h.cone.eventually_gt_atTop (100*C)] with x hq hl hd hu hv hg
  simp only [comp_apply] at hv hg
  have hp := (Real.exp_pos _).trans hv
  rw [dist_zero_right,norm_div,div_lt_one hp] at hu
  refine ⟨hc,hq.1,hq.2.1,hl,hq.2.2,hu,(Real.lt_log_iff_exp_lt hp).mpr hv,?_,hd⟩
  rw [pivot_re,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log hp (le_add_of_nonneg_left zero_le_two)) (by positivity)).trans_lt ?_
  exact (lt_div_iff₀ (Real.log_pos (by linarith))).mp hg

end Hilbert16.Interior.Contour
