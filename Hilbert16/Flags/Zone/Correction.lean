module

public import Hilbert16.Flags.TrialRobust

@[expose] public section

/-! A perturbation of a logarithmic scale changes the side
correction by at most the cost of changing the scale itself. -/

noncomputable section
open Function Filter Set Topology Asymptotics Metric
namespace Hilbert16.Flags.Layout.TargetFamily
variable {β : Type} {m : Filter β} {f g : β → ℂ} {W t : β → ℝ} {q : ℝ}

private lemma log_step {x y : ℂ} (hx : 2 ≤ x.re) (hy : ‖y-x‖ ≤ 1) :
    ‖Complex.log y - Complex.log x‖ ≤ ‖y-x‖ := by
  have hu (z : ℂ) (hz : z ∈ closedBall x 1) : 0 < z.re ∧ 1 ≤ ‖z‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hv : |z.re-x.re| ≤ 1 := (Complex.abs_re_le_norm (z-x)).trans hz
    have hh : 1 ≤ z.re := by linarith [(abs_le.mp hv).1]
    exact ⟨by linarith,hh.trans (Complex.re_le_norm z)⟩
  rw [← one_mul ‖y-x‖]
  refine (convex_closedBall x 1).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (Complex.hasDerivAt_log (.inl (hu z hz).1)).differentiableAt)
    ?_ (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall,dist_eq_norm])
  intro z hz
  rw [(Complex.hasDerivAt_log (.inl (hu z hz).1)).deriv,norm_inv]
  exact inv_le_one_of_one_le₀ (hu z hz).2

lemma exp_change (hw : (Complex.exp ∘ f) =O[m] W) (hv : (g-f) =O[m] t)
    (ht : Tendsto t m (𝓝 0)) :
    ((Complex.exp ∘ g) - (Complex.exp ∘ f)) =O[m] (W*t) := by
  refine IsBigO.trans ?_ (hw.mul hv)
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(hv.trans_tendsto ht).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx
  rw [Pi.sub_apply] at hx
  have he : Complex.exp (g x) - Complex.exp (f x) = (Complex.exp (g x-f x)-1)*Complex.exp (f x) := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  simp only [Pi.sub_apply,comp_apply,he,norm_mul]
  exact (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hx) (norm_nonneg _)).trans_eq (by ring)

lemma correction_change (hq : 0 ≤ q) (hf : ∀ᶠ x in m, 2 ≤ (f x).re)
    (hw : (Complex.exp ∘ f) =O[m] W) (hv : (g-f) =O[m] t)
    (ht : Tendsto t m (𝓝 0)) :
    ((correction q ∘ g) - (correction q ∘ f)) =O[m] (W*t) := by
  let J := fun z : ℂ => z - (q:ℂ)*Complex.log z
  have hl : (Complex.log ∘ g - Complex.log ∘ f) =O[m] (g-f) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [hf,(hv.trans_tendsto ht).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx hy
    exact log_step hx hy
  have hj : (J ∘ g - J ∘ f) =O[m] t := by
    refine (hv.sub ((hl.trans hv).const_mul_left (q:ℂ))).congr_left fun x => ?_
    simp only [Pi.sub_apply,comp_apply,J]
    ring
  have hc : (correction q ∘ f) =O[m] (Complex.exp ∘ f) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [hf] with x hx
    have hu : 1 ≤ ‖f x‖ := by linarith [Complex.re_le_norm (f x)]
    simp only [comp_apply,norm_correction q (lt_of_lt_of_le zero_lt_one hu)]
    exact div_le_self (norm_nonneg _) (Real.one_le_rpow hu hq)
  exact exp_change (hc.trans hw) hj ht
end Hilbert16.Flags.Layout.TargetFamily
