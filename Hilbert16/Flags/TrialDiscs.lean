module

public import Hilbert16.Flags.TestTangentLimit
public import Hilbert16.Implicit.Tube

@[expose] public section

/-! The parameter in the implicit equation varies in a
closed complex disc whose radius may vanish. -/

noncomputable section
open Function Filter Set Topology Metric
open scoped NNReal
namespace Hilbert16.Flags
variable {β : Type} {m : Filter β} {r : β → ℝ}

def discs (m : Filter β) (r : β → ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {p | ‖p.2‖ ≤ r p.1}

namespace discs

theorem every {P : β × ℂ → Prop} :
    (∀ᶠ p in discs m r,P p) ↔ ∀ᶠ x in m,∀ t : ℂ,‖t‖ ≤ r x → P (x,t) := by
  rw [discs,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono (fun x hx t ht => hx (x,t) rfl ht)
  · intro h
    filter_upwards [h] with x hx
    rintro ⟨x',t⟩ rfl ht
    exact hx t ht

theorem base : Tendsto Prod.fst (discs m r) m :=
  map_le_iff_le_comap.mpr inf_le_left

theorem width : ∀ᶠ p in discs m r,‖p.2‖ ≤ r p.1 :=
  every.mpr (.of_forall fun _ _ h => h)

theorem select {s : β → ℂ} (hs : ∀ᶠ x in m,‖s x‖ ≤ r x) :
    Tendsto (fun x => (x,s x)) m (discs m r) :=
  fun _ ht => ((every.mp ht).and hs).mono fun _ h => h.1 _ h.2

def correction (c : ℂ) : ℂ →L[ℂ] ℂ := c⁻¹ • ContinuousLinearMap.id ℂ ℂ

lemma error {H : ℂ → ℂ} {t c d : ℂ} (ht : HasDerivAt H d t) (hd : ‖1-c⁻¹*d‖ ≤ 1/2) :
    ‖ContinuousLinearMap.id ℂ ℂ - (correction c).comp (fderiv ℂ H t)‖ ≤ (1/2:ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [ht.hasFDerivAt.fderiv]
  change ‖x - c⁻¹*(x*d)‖ ≤ _
  rw [show x-c⁻¹*(x*d) = (1-c⁻¹*d)*x by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg x)

variable {H : β → ℂ → ℂ} {d : β × ℂ → ℂ} {c : ℂ}

theorem trial (hc : c ≠ 0) (hd : ∀ᶠ p in discs m r,HasDerivAt (H p.1) (d p) p.2)
    (ht : Tendsto d (discs m r) (𝓝 c)) :
    ∀ᶠ x in m,Implicit.Trial (H x) (correction c) (1/2) (closedBall 0 (r x)) := by
  have hu := ((ht.const_mul c⁻¹).const_sub 1).norm
  rw [inv_mul_cancel₀ hc,sub_self,norm_zero] at hu
  have he := hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have hi : Injective (correction c) := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h
  filter_upwards [every.mp (hd.and he)] with x hx
  refine ⟨by norm_num,hi,convex_closedBall _ _,?_,?_⟩
  · exact fun t ht => (hx t (by simpa using ht)).1.differentiableAt
  intro t ht
  obtain ⟨h₁,h₂⟩ := hx t (by simpa using ht)
  exact error h₁ h₂

theorem solve (ht : ∀ᶠ x in m,Implicit.Trial (H x) (correction c) (1/2) (closedBall 0 (r x)))
    (hr : ∀ᶠ x in m,2*‖c⁻¹*H x 0‖ ≤ r x) :
    ∃ s : β → ℂ,∀ᶠ x in m,‖s x‖ ≤ 2*‖c⁻¹*H x 0‖ ∧ ‖s x‖ ≤ r x ∧ H x (s x) = 0 ∧
      ∀ t,‖t‖ ≤ r x → H x t = 0 → t = s x := by
  classical
  let P := fun x t => ‖t‖ ≤ 2*‖c⁻¹*H x 0‖ ∧ ‖t‖ ≤ r x ∧ H x t = 0 ∧
    ∀ z,‖z‖ ≤ r x → H x z = 0 → z = t
  have he : ∀ᶠ x in m,∃ t,P x t := by
    filter_upwards [ht,hr] with x ht hr
    have hc : ‖correction c (H x 0)‖ ≤ (1-((1/2:ℝ≥0):ℝ))*(2*‖c⁻¹*H x 0‖) := by
      change ‖c⁻¹*H x 0‖ ≤ (1-1/2)*(2*‖c⁻¹*H x 0‖)
      linarith
    obtain ⟨t,h,h₀,hu⟩ := ht.solve (by positivity) (closedBall_subset_closedBall hr) hc
    have hv : ‖t‖ ≤ 2*‖c⁻¹*H x 0‖ := by simpa using h
    exact ⟨t,hv,hv.trans hr,h₀,fun z hz => hu z (by simpa using hz)⟩
  exact ⟨fun x => Classical.epsilon (P x),he.mono fun _ hx => Classical.epsilon_spec hx⟩

end discs
end Hilbert16.Flags

