module

public import Hilbert16.Flags.Segment.Rate
public import Hilbert16.Flags.Zone.Correction

@[expose] public section

/-! Stability of an angle at the turn. A relative error in its
cosine suffices for both collar and side samples. -/

noncomputable section
open Set Filter Function Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
open Implicit
variable {β : Type} {m : Filter β} {U : β → ℝ} {f g : β → ℂ} {a p : ℝ}

lemma relative_turn {x y : ℂ} (hx : |x.im| ≤ Real.pi/2) (hr : 1 ≤ (Complex.exp x).re)
    (he : ‖y-x‖*‖Complex.exp x‖ ≤ 1/10) :
    |y.im| ≤ Real.pi/2 ∧ |Real.cos y.im-Real.cos x.im| ≤ Real.cos x.im/10 := by
  rw [Complex.exp_re] at hr
  rw [Complex.norm_exp] at he
  have hp : ‖y-x‖ ≤ Real.cos x.im/10 := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos x.re)
    linarith
  have ha : |y.im-x.im| ≤ ‖y-x‖ := Complex.abs_im_le_norm (y-x)
  have hb := (cos_right_angle (abs_nonneg _) hx).2
  rw [Real.cos_abs] at hb
  exact ⟨by linarith [abs_sub_abs_le_abs_sub y.im x.im,norm_nonneg (y-x)],
    (Real.abs_cos_sub_cos_le y.im x.im).trans (ha.trans hp)⟩

lemma turn_estimate (hu : Tendsto U m atTop) (ha : 0 < a)
    (h : Rate m U a (fun x => g x-f x)) (he : Rate m U 0 (Complex.exp ∘ f)) :
    Tendsto (fun x => ‖g x-f x‖*‖Complex.exp (f x)‖) m (𝓝 0) :=
  (h.mul_slow he (.of_forall fun _ => by rw [Real.norm_of_nonneg (by positivity)];rfl)).vanishesAt hu ha

lemma correction_limit (hu : Tendsto U m atTop) (ha : 0 < a) (hp : 0 ≤ p)
    (hl : Tendsto (fun x => (Complex.exp (f x)).re) m atTop)
    (h : Rate m U a (fun x => g x-f x)) (he : Rate m U 0 (Complex.exp ∘ f)) :
    Tendsto (fun x => correction p (g x)-correction p (f x)) m (𝓝 0) := by
  have hr : ∀ᶠ x in m,2 ≤ (f x).re := by
    filter_upwards [hl.eventually_ge_atTop (Real.exp 2)] with x hx
    have hz := hx.trans (Complex.re_le_norm _)
    rwa [Complex.norm_exp,Real.exp_le_exp] at hz
  have ht := (h.vanishesAt hu ha).norm
  rw [norm_zero] at ht
  have hb := correction_change hp hr (isBigO_refl (Complex.exp ∘ f) m).norm_right (isBigO_refl (g-f) m).norm_right ht
  exact hb.trans_tendsto ((turn_estimate hu ha h he).congr' (.of_forall fun x => mul_comm _ _))

lemma split_cuff {δ u v : ℝ} (hd : 0 < δ) (hl : 2/3*δ ≤ u) (hu : u ≤ 3/2*δ)
    (he : |v-u| ≤ |u|/10) :
    (2/3*(4/5*δ) ≤ v ∧ v ≤ 3/2*(4/5*δ)) ∨ (2/3*(5/4*δ) ≤ v ∧ v ≤ 3/2*(5/4*δ)) := by
  rw [abs_of_pos (by linarith : 0 < u),abs_le] at he
  rcases le_total v δ with h|h
  · left; constructor <;> linarith
  right; constructor <;> linarith

end Hilbert16.Flags.Layout.TargetFamily
