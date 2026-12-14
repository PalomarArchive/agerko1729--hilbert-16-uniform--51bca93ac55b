module

public import Hilbert16.Flags.ScaledGradient
public import Hilbert16.Flags.NearestZero

@[expose] public section

/-! Newton contraction for a shrinking family of
approximately holomorphic transverse discs. -/

noncomputable section
open Function Filter Set Topology Complex Metric Asymptotics
open scoped NNReal
namespace Hilbert16.Flags.discs
open DiscEstimate CauchyGreen
variable {β : Type} {m : Filter β} {r : β → ℝ} {F : β → ℂ → ℂ} {c : ℂ}

structure Secant (m : Filter β) (r : β → ℝ) (F : β → ℂ → ℂ) (c : ℂ) : Prop where
  width : ∀ᶠ x in m,r x ∈ Ioc 0 1
  regular : ∀ᶠ p in discs m (fun x => 3*r x),ContDiffAt ℝ 2 (F p.1) p.2
  defect : Tendsto (fun p => jetNorm (dbar (F p.1)) p.2) (discs m (fun x => 3*r x)) (𝓝 0)
  small : (fun p => F p.1 p.2 - F p.1 0 - p.2*c) =o[discs m (fun x => 3*r x)] (r ∘ Prod.fst)

variable (h : Secant m r F c)
include h

theorem Secant.gradient :
    Tendsto (fun p => fderiv ℝ (F p.1) p.2) (discs m r) (𝓝 (DiscEstimate.gradient c)) := by
  obtain ⟨C,hC,h₁⟩ := gradient_small_disc
  refine Metric.tendsto_nhds.mpr fun ε he => every.mpr ?_
  have hv := h.defect.eventually_le_const (div_pos (by positivity : 0 < ε/3) hC)
  filter_upwards [h.width,every.mp (h.regular.and (hv.and (h.small.bound (by positivity : 0 < ε/3))))] with x hr hx
  intro z hz
  rw [dist_eq_norm]
  refine (h₁ (M:=ε/3) (E:=ε/3/C) hr hz ?_).trans_lt ?_
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := hx w hw
    exact ⟨h₁,by simpa [Real.norm_of_nonneg hr.1.le,mul_comm] using h₃,h₂⟩
  rw [mul_div_cancel₀ _ hC.ne'];linarith

theorem Secant.trial (hc : c ≠ 0) :
    ∀ᶠ x in m,Implicit.Trial (F x) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 (r x)) := by
  let A := DiscEstimate.gradient c⁻¹
  have he : Continuous (fun f : ℂ →L[ℝ] ℂ => ‖ContinuousLinearMap.id ℝ ℂ - A.comp f‖) := by fun_prop
  have hi : Injective A := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h
  have h₁ : A.comp (DiscEstimate.gradient c) = ContinuousLinearMap.id ℝ ℂ := by
    ext z; change c⁻¹*(c*z) = z;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have ht := he.continuousAt.tendsto.comp h.gradient
  simp only [h₁,sub_self,norm_zero] at ht
  filter_upwards [h.width,every.mp h.regular,every.mp (ht.eventually_le_const (by norm_num : (0:ℝ)<1/2))]
    with x hr ha hd
  exact ⟨by norm_num,hi,convex_closedBall _ _,fun z hz => (ha z
    ((mem_closedBall_zero_iff.mp hz).trans (by linarith [hr.1]))).differentiableAt (by norm_num),
      fun z hz => hd _ (mem_closedBall_zero_iff.mp hz)⟩

theorem Secant.solve (hc : c ≠ 0) (hs : (fun x => F x 0) =o[m] r) :
    (fun x => nearestZero (F x)) =o[m] r ∧
      ∀ᶠ x in m,‖nearestZero (F x)‖ < r x ∧ F x (nearestZero (F x)) = 0 ∧
        ∀ z,‖z‖ ≤ r x → F x z = 0 → z = nearestZero (F x) := by
  let A := DiscEstimate.gradient c⁻¹
  have hv {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,2*‖A (F x 0)‖ ≤ ε*‖r x‖ := by
    filter_upwards [(hs.const_mul_left (2*c⁻¹)).bound he] with x hx
    rw [mul_assoc,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hx
    exact hx
  have hd : ∀ᶠ x in m,‖nearestZero (F x)‖ ≤ 2*‖A (F x 0)‖ ∧
      ‖nearestZero (F x)‖ < r x ∧ F x (nearestZero (F x)) = 0 ∧
        ∀ z,‖z‖ ≤ r x → F x z = 0 → z = nearestZero (F x) := by
    filter_upwards [h.trial hc,h.width,hv (by norm_num : (0:ℝ)<1/2)] with x ht hr hv
    rw [Real.norm_of_nonneg hr.1.le] at hv
    have hp : 2*‖A (F x 0)‖ < r x := by linarith [hr.1]
    have he : ‖A (F x 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖A (F x 0)‖) := by
      change _ ≤ (1-1/2)*_;linarith
    obtain ⟨t,h,h₀,hu⟩ := ht.solve (by positivity) (closedBall_subset_closedBall hp.le) he
    have h₁ : ‖t‖ ≤ 2*‖A (F x 0)‖ := mem_closedBall_zero_iff.mp h
    have h₂ : ∀ z,‖z‖ ≤ r x → F x z = 0 → z = t := fun z hz => hu z (mem_closedBall_zero_iff.mpr hz)
    rw [nearestZero_eq (h₁.trans hp.le) h₀ h₂]
    exact ⟨h₁,h₁.trans_lt hp,h₀,h₂⟩
  exact ⟨isLittleO_iff.mpr fun ε he => (hd.and (hv he)).mono fun _ h => h.1.1.trans h.2,hd.mono fun _ h => h.2⟩

end Hilbert16.Flags.discs

