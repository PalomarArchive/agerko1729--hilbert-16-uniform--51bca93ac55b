module

public import Hilbert16.Transfer.Freeze.Radius
public import Hilbert16.Transfer.One.Intermediate

@[expose] public section

/-! Lower-coordinate representatives for affine actions including
faster dependent rates. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j r : Fin (n+1)} {e ρ : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {z : Point n Y}

def depAction (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (r : Fin (n+1)) (c : Fin (n+1) → ℝ)
    (ρ : ℝ) (g : Y → ℂ) (z : Point n Y) :=
  (ρ:ℂ)*L.depScale bg r z + ((∑ j ∈ Finset.Iio r,(c j:ℂ)*L.depScale bg j z) + g z.2)

lemma Balanced.depAction [l.NeBot] (h : L.Balanced bg z) (hd : L.dep r) (hl : L.child r ≤ i)
    (hc : ∀ j < r,c j ≠ 0 → L.dep j) (ρ : ℝ) (g : Y → ℂ) :
    L.depAction bg r c ρ g (lowerPoint i z) = (ρ:ℂ)*z.1 r + ((∑ j ∈ Finset.Iio r,(c j:ℂ)*z.1 j) + g z.2) := by
  rw [Layout.depAction,h.depScale hd hl]
  refine congrArg (fun t => (ρ:ℂ)*z.1 r + (t + g z.2)) (Finset.sum_congr rfl (fun j hj => ?_))
  by_cases h' : c j = 0
  · simp [h']
  have ht := Finset.mem_Iio.mp hj
  have hu := hc j ht h'
  rw [h.depScale hu ((L.head_difference hd hu ht).1.trans hl)]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma depAction_analytic (ha : ∀ j,AnalyticAt ℂ (bg j) z.2) (hg : AnalyticAt ℂ g z.2) :
    AnalyticAt ℂ (L.depAction bg r c ρ g) z :=
  (analyticAt_const.mul (affine_analytic (ha r)).cexp).add
    ((Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (affine_analytic (ha j)).cexp).add
      (hg.comp_of_eq analyticAt_snd rfl))

namespace Moving
variable [l.NeBot] [m.NeBot] (h : T.Inputs bg J K ord) (e : ℝ)
  (hd : L.dep r) (hl : L.child r ≤ i) (hu : i < r) (hc : ∀ j < r,c j ≠ 0 → L.dep j)
  (hA : 0 < A) (hs : L.GapBuffer A) (hb : ∀ j,AnalyticOnNhd ℂ (bg j) J) (hg : AnalyticOnNhd ℂ g J)
include h hd hl hA hs hb

lemma Inputs.scale_smaller (hj : L.dep j) (hr : j < r) :
    Tendsto (fun v => L.depScale bg j v.2 / T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
  have ht := h.scale_ratio i e hj ((L.head_difference hd hj hr).1.trans hl) (hb j)
  obtain ⟨M,hM⟩ := h.control
  have hq := (T.relative_gap hA hs hM hd hj hr hl 0).comp (T.halo_zone ord i e)
  have hp : Tendsto (fun v => T.Z j v.1 / T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hq)).congr' (.of_forall fun v => ?_)
    change Real.exp (-((T.logScale r _).re-(T.logScale j _).re)) = ‖Complex.exp _/Complex.exp _‖
    rw [neg_sub,Real.exp_sub,norm_div,Complex.norm_exp,Complex.norm_exp]; rfl
  have hh := ht.mul hp
  rw [mul_zero] at hh
  exact hh.congr' (.of_forall fun _ => div_mul_div_cancel₀ (Complex.exp_ne_zero _))

include hu hc hg

lemma Inputs.halo_action_ratio (ρ : ℝ) :
    Tendsto (fun v => L.depAction bg r c ρ g v.2 / T.Z r v.1) (T.halo ord i e) (𝓝 (ρ:ℂ)) := by
  have hp := (h.scale_ratio i e hd hl (hb r)).const_mul (ρ:ℂ)
  have ht j (hj : j ∈ Finset.Iio r) :
      Tendsto (fun v => (c j:ℂ)*(L.depScale bg j v.2/T.Z r v.1)) (T.halo ord i e) (𝓝 0) := by
    by_cases h' : c j = 0
    · simp only [h',Complex.ofReal_zero,zero_mul];exact tendsto_const_nhds
    have hu := Finset.mem_Iio.mp hj
    simpa only [mul_zero] using (h.scale_smaller e hd hl hA hs hb (hc j hu h') hu).const_mul (c j:ℂ)
  obtain ⟨C,hC⟩ := h.halo_ord_bound i e hg
  have hr := (T.modulus_large hd hl hu 0).comp (T.halo_zone ord i e)
  have hq : Tendsto (fun v => g v.2.2/T.Z r v.1) (T.halo ord i e) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hr (a := C))
    filter_upwards [hC] with v hv
    rw [norm_div,comp_apply,T.modulus_eq]
    exact div_le_div_of_nonneg_right hv.2 (norm_nonneg _)
  simpa only [depAction,add_div,Finset.sum_div,mul_div_assoc,mul_one,Finset.sum_const_zero,add_zero] using
    hp.add ((tendsto_finsetSum _ ht).add hq)

lemma Inputs.halo_action (hρ : 0 < ρ) :
    ∃ D,∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (L.depAction bg r c ρ g) v.2 ∧
      ρ/2*‖T.Z r v.1‖ ≤ ‖L.depAction bg r c ρ g v.2‖ ∧ ‖L.depAction bg r c ρ g v.2‖ ≤ Real.exp (D*(1+T.re i v.1)) := by
  have hr := (h.halo_action_ratio e hd hl hu hc hA hs hb hg ρ).norm
  rw [Complex.norm_real,Real.norm_of_nonneg hρ.le] at hr
  have hp := hr.eventually (Icc_mem_nhds (half_lt_self hρ) (show ρ < 2*ρ by linarith))
  obtain ⟨M,hM⟩ := h.control
  obtain ⟨E,hE,C,hC,he⟩ := T.dependent_growth hA hd hl hM 0
  have ha : ∀ᶠ v in T.halo ord i e,∀ j,AnalyticAt ℂ (bg j) v.2.2 :=
    eventually_all.mpr fun j => (h.halo_ord_bound i e (hb j)).choose_spec.mono fun _ hx => hx.1
  refine ⟨|2*ρ|+E+C,?_⟩
  filter_upwards [ha,(h.halo_ord_bound i e hg).choose_spec,hp,(T.halo_zone ord i e).eventually he,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v ha hg hp he hu
  have hz : 0 < ‖T.Z r v.1‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  change ‖T.Z r v.1‖ ≤ Real.exp (E * T.re i v.1 + C) at he
  rw [norm_div] at hp
  refine ⟨depAction_analytic ha hg.1,(le_div_iff₀ hz).mp hp.1,((div_le_iff₀ hz).mp hp.2).trans ?_⟩
  rw [add_assoc,add_mul,Real.exp_add]
  exact mul_le_mul (Gevrey.constant_exp _ (by linarith))
    (he.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hC hu]))) hz.le (Real.exp_pos _).le

end Moving
end Hilbert16.Flags.Layout
