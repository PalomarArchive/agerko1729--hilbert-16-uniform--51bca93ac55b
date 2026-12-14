module

public import Hilbert16.Flags.Zone.Nearby

@[expose] public section

/-! High order changes of the target preserve activity, including
exclusion of all the higher cores. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
def heightPow (P : L.TargetFamily m B (Y := Y)) (d : ℕ) (x : β) := |(P.place x).im|^(d+3)

namespace MotionGap

lemma reindex (h : P.MotionGap U δ) {π : γ → β} (hπ : Tendsto π s m) :
    (P.reindex hπ).MotionGap (U.reindex hπ) (δ ∘ π) :=
  ⟨congrArg (· ∘ π) h.anchor,h.place.comp_tendsto hπ,
    fun i hi => (h.target i hi).comp_tendsto hπ,fun i hi => (h.center i hi).comp_tendsto hπ⟩

lemma flip (h : P.MotionGap U δ) {δ' : β → ℝ} (he : δ =O[m] δ') : U.MotionGap P δ' := by
  refine ⟨h.anchor.symm,?_,fun i hi => ?_,fun i hi => ?_⟩
  · exact (h.place.neg_left.trans he).congr_left fun _ => neg_sub _ _
  · exact ((h.target i hi).neg_left.trans he).congr_left fun _ => neg_sub _ _
  exact ((h.center i hi).neg_left.trans he).congr_left fun _ => neg_sub _ _

variable (h : P.MotionGap U (P.heightPow d)) (hv : Tendsto (fun x => (P.place x).im) m (𝓝 0))
include h hv

lemma small : Tendsto (fun x => (U.place x).im) m (𝓝 0) := by
  have hd : Tendsto (P.heightPow d) m (𝓝 0) := by
    unfold heightPow
    simpa only [abs_zero,zero_pow (by omega : d+3 ≠ 0)] using hv.abs.pow (d+3)
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (h.place.trans_tendsto hd)
  simpa only [comp_apply,Pi.sub_apply,Complex.sub_im,Complex.zero_im,zero_add,sub_add_cancel] using ht.add hv

lemma symm : U.MotionGap P (U.heightPow d) := by
  obtain ⟨C,hC⟩ := h.place.bound
  have hu := (hv.abs.pow (d+2)).const_mul C
  simp only [abs_zero,zero_pow (by omega : d+2 ≠ 0),mul_zero] at hu
  have hh : (fun x => |(P.place x).im|) =O[m] (fun x => |(U.place x).im|) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hC,hu.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with x hx hu
    rw [Pi.sub_apply,heightPow,Real.norm_of_nonneg (by positivity),show d+3=(d+2)+1 by omega,pow_succ,← mul_assoc] at hx
    have ht := (Complex.abs_im_le_norm (U.place x-P.place x)).trans hx
    rw [Complex.sub_im,abs_sub_comm] at ht
    simp only [Real.norm_eq_abs,abs_abs]
    linarith [abs_sub_abs_le_abs_sub (P.place x).im (U.place x).im,
      mul_le_mul_of_nonneg_right hu (abs_nonneg (P.place x).im)]
  exact h.flip (hh.pow (d+3))

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K J : Set Y} (S : P.Attains bg K) (T : U.Attains bg J)
include S T

theorem move_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hw := hc.mono fun _ hx => hx.1.2.1
  exact h.core S T ht he ((S.forward_bounds hw).height_loss hw hv d) hc

theorem carry_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε →
      U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  let D := {x | P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε}
  have hi : Tendsto id (m ⊓ 𝓟 D) m := tendsto_id.mono_left inf_le_left
  have hh : (P.reindex hi).MotionGap (U.reindex hi) ((P.reindex hi).heightPow d) := h.reindex hi
  refine eventually_inf_principal.mp (hh.move_core (hv.comp hi) (S.reindex hi) (T.reindex hi) ht he (i:=i) ?_)
  exact eventually_inf_principal.mpr (.of_forall fun _ hx => hx)

theorem active {e e' : ℝ} (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  have hf := S.zone_bounds hA hp hq hd (hc.mono fun _ hh => hh.1)
  have hz := hf.moving_zone (by linarith) hq h S T (hf.height_loss hv)
  have hr := eventually_all.mpr ((h.symm hv).carry_core (h.small hv) T S he he')
  filter_upwards [hz,hc,hr] with x hz hc hr
  exact ⟨hz.1,fun j hj hh => hc.2 j hj (hr j hh)⟩

end MotionGap
end Hilbert16.Flags.Layout.TargetFamily
