module

public import Hilbert16.Flags.SmoothTrials
public import Hilbert16.Flags.JetRoot

@[expose] public section

/-! A fixed open neighbourhood of the limiting slope suffices
for a real Newton trial. The perturbation of the current complex
linearization is allowed to depend on the sample. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.DiscEstimate

structure Window (c : ℂ) where
  domain : Set ℂ
  near : domain ∈ 𝓝 c
  bound : ℝ
  unit : c ≠ 0
  control : ∀ᶠ T : ℂ →L[ℝ] ℂ in 𝓝 0,∀ a ∈ domain,
    let F := gradient a + T
    ‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp F‖ ≤ 1/2 ∧ IsUnit F ∧ ‖Ring.inverse F‖ ≤ bound

variable {c : ℂ}
theorem gradient_unit (hc : c ≠ 0) : IsUnit (gradient c) := by
  refine ⟨⟨_,gradient c⁻¹,?_,?_⟩,rfl⟩
  · ext t;change c*(c⁻¹*t) = t;rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  ext t;change c⁻¹*(c*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem window (hc : c ≠ 0) : Nonempty (Window c) := by
  obtain ⟨d,hd⟩ := gradient_unit hc
  have hi := (analyticAt_inverse (𝕜:=ℝ) d).continuousAt.norm.tendsto
  rw [hd] at hi
  let H := fun F : ℂ →L[ℝ] ℂ => ‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp F‖
  have ha : Continuous H := by unfold H;fun_prop
  have hb : H (gradient c) < 1/2 := by
    have h : (gradient c⁻¹).comp (gradient c) = ContinuousLinearMap.id ℝ ℂ := by
      ext t;change c⁻¹*(c*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    simp [H,h]
  have hs := (ha.continuousAt.tendsto.eventually_le_const hb).and
    ((Units.isOpen.eventually_mem (gradient_unit hc)).and (hi.eventually_le_const (lt_add_one _)))
  let A := fun p : ℂ × (ℂ →L[ℝ] ℂ) => gradient p.1+p.2
  have hg : Continuous A := by unfold A gradient;fun_prop
  have ht : Tendsto A (𝓝 (c,0)) (𝓝 (gradient c)) := by simpa [A] using hg.continuousAt (x:=(c,0)) |>.tendsto
  obtain ⟨S,hS,T,hT,h⟩ := mem_nhds_prod_iff.mp (ht.eventually hs)
  exact ⟨⟨S,hS,_,hc,Filter.mem_of_superset hT fun x hx a ha => h (a:=(a,x)) ⟨ha,hx⟩⟩⟩

theorem Window.apply {β : Type} {m : Filter β} (W : Window c) {F : β → ℂ →L[ℝ] ℂ} {a : β → ℂ}
    (ha : ∀ᶠ t in m,a t ∈ W.domain) (he : Tendsto (fun t => F t-gradient (a t)) m (𝓝 0)) :
    ∀ᶠ t in m,‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp (F t)‖ ≤ 1/2 ∧
      IsUnit (F t) ∧ ‖Ring.inverse (F t)‖ ≤ W.bound := by
  filter_upwards [ha,he.eventually W.control] with t ha he
  simpa only [add_sub_cancel] using he _ ha

end Hilbert16.Flags.DiscEstimate
