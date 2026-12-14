module

public import Hilbert16.Interior.SectorPivots
public import Hilbert16.Interior.SectorInner

@[expose] public section

/-! # Growth envelopes and logarithmic amplitudes at separated clocks -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Pivots
variable [l.NeBot] (D : Pivots L r) {s : ℝ} (hs : 0 < s)
    (h : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hp : P.Ready (s • D.gap))
    {u : Y → ℂ} (hu : AnalyticOnNhd ℂ u J)
include hs h hp hu

theorem proportion (hs' : s ≤ 1) (hv : ∀ y ∈ J,‖u y‖ ≤ 2)
    {F : Point n Y → ℂ} (hF : ∀ w ∈ L.proper bg,w.2 ∈ J → D.u*‖D.clock w‖ ≤ 2*‖F w‖) :
    (D.power P hs h hp hu).Proportion r D.v s F := by
  intro w hw hy
  have hc : 0 < D.u*‖D.clock w‖ := by
    rw [D.clock_eq hw,Complex.norm_exp]; exact mul_pos D.small (Real.exp_pos _)
  have hr : 0 < D.v*‖w.1 r‖ := by rw [hw _ D.high,Complex.norm_exp]; exact mul_pos D.large (Real.exp_pos _)
  have ht := hF w hw hy
  have hf : 0 < ‖F w‖ := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.log_le_log hc ht) hs.le
  have hb := mul_le_of_le_one_left (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) hs'
  rw [D.power_eq,norm_mul,ratio,Complex.norm_exp,mul_assoc 2 D.v,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hr.ne']
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hf.ne'] at he
  have hn : (-(s:ℂ)*D.height bg w).re ≤
      (s*(Real.log ‖F w‖-(Real.log 2+Real.log (D.v*‖w.1 r‖)))+Real.log 2)+Real.log 2 := by
    rw [neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,D.height_re hw]
    linarith
  refine (mul_le_mul (Real.exp_le_exp.mpr hn) (hv _ hy) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
omit hu
theorem ratio_normal : P.Normal (D.ratio bg s) r.isLt.le (fun _ => 0) := by
  have hu : AnalyticOnNhd ℂ (fun _ : Y => (1:ℂ)) J := fun _ _ => analyticAt_const
  let W := D.power P hs h hp hu
  have he (w) : W.value w = D.ratio bg s w := (D.power_eq P hs h hp hu w).trans (mul_one _)
  exact (W.before D.first.choose_spec.1).congr fun w _ => he w

theorem log_normal (hr : ∀ i,P.Ready (s • D.gap-L.coeff i)) :
    P.Normal (fun w => D.ratio bg s w * D.height bg w) r.isLt.le (fun _ => 0) := by
  have hu : AnalyticOnNhd ℂ (fun _ : Y => (1:ℂ)) J := fun _ _ => analyticAt_const
  let W := D.power P hs h hp hu
  have he (w) : W.value w = D.ratio bg s w := (D.power_eq P hs h hp hu w).trans (mul_one _)
  have hh := W.logarithm D.first.choose_spec.1 D.gap D.full
    (fun i hi => le_of_not_gt fun ht => hi (D.first.choose_spec.2.1.2 _ ht)) h hr
  have hf := Normal.mul (W.before D.first.choose_spec.1) (P.ordinary (D.log_hol h) r.isLt.le)
  have hv := (Normal.add hh hf).change (g':=fun _ => 0) id (fun _ => funext fun y => by simp)
  refine hv.congr fun w _ => ?_
  simp only [Pi.add_apply,Pi.mul_apply,he,Function.comp_apply,height,mul_add]

end Pivots
end Canvas
end Hilbert16.Flags.Layout
