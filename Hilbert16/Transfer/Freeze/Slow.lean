module

public import Hilbert16.Transfer.Freeze.Clock
public import Hilbert16.Transfer.Freeze.Profile

@[expose] public section

/-! The damping estimates persist on the ambient balls. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer Moving Cluster.Residue
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  {P : SmallSlope V F} {H : Point n Y → ℂ}

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) (hv : P.s ≤ i) (e : ℝ)
include h hs hv

lemma halo_slow :
    Tendsto (fun v => (P.W v.2).re) (T.halo ord i e) atTop ∧
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ P.W v.2 ∧ (T.eval ord P.W v.1).re ≤ 2*(P.W v.2).re := by
  have hu := (T.halo_zone ord i e).mono_right (T.zone_le hv 0)
  have hz := hu.eventually (P.E.shape h P.lt.le hs.1 P.slow hs.2.2.1)
  have hl : Tendsto (fun v => (T.eval ord P.W v.1).re) (T.halo ord i e) atTop := by
    refine tendsto_atTop_mono' _ ?_ (((T.re_large P.s 0).comp hu).const_mul_atTop (half_pos P.slow))
    filter_upwards [hz] with v hx
    rw [comp_apply,T.radial];exact hx.lower
  have hb : ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ P.W v.2 ∧ (T.eval ord P.W v.1).re ≤ 2*(P.W v.2).re := by
    filter_upwards [P.E.high_halo h hv P.σ e,hl.eventually_ge_atTop 2] with v hx hr
    have hw := (Complex.abs_re_le_norm _).trans hx.2
    change |(P.W v.2).re - (T.eval ord P.W v.1).re| ≤ 1 at hw
    exact ⟨hx.1,by linarith [neg_le_of_abs_le hw]⟩
  refine ⟨tendsto_atTop_mono' _ ?_ (hl.atTop_div_const (by norm_num : (0:ℝ)<2)),hb⟩
  exact hb.mono fun _ hx => by linarith [hx.2]

omit h hs hv [m.NeBot] in
lemma perturb_exponential {X : Type*} {u : Filter X} {z w : X → ℂ} {b : ℝ}
    (hz : Tendsto (fun x => (z x).re/Real.log (2+‖z x‖)) u atTop)
    (hw : ∀ᶠ x in u,‖w x-z x‖ ≤ 1 ∧ (z x).re ≤ 2*(w x).re) (hp : 0 < b) :
    ∀ᶠ x in u,‖w x‖ < Real.exp (b*(w x).re) := by
  filter_upwards [hz.eventually_gt_atTop (2/b),hw] with x hz hw
  rw [div_lt_div_iff₀ hp (Real.log_pos (by linarith [norm_nonneg (z x)]))] at hz
  have hh : Real.log (2+‖z x‖) < b*(w x).re := by linarith [mul_le_mul_of_nonneg_left hw.2 hp.le]
  rw [Real.log_lt_iff_lt_exp (by positivity)] at hh
  linarith [norm_sub_norm_le (w x) (z x)]

omit hs in
lemma Saturated.halo_afford (ht : P.Saturated t) (hs : P.Prepared A) (hi : i < r) (he : e ∈ Ioc (0:ℝ) 1)
    {C : ℝ} (hc : 0 ≤ C) : ∀ᶠ v in T.halo ord i e,C ≤ T.breadth t v.1*(P.W v.2).re := by
  have hp := T.halo_annulus ord i e he
  filter_upwards [hp.eventually (ht.afford h hs hi hv (D := 2*C) (by positivity)),hp.eventually (T.breadth_pos hi 0 t),
    (halo_slow h hs.1 hv e).2] with v h₁ h₂ h₃
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃.2 h₂.le]

end Hilbert16.Flags.Layout.SmallSlope
