module

public import Hilbert16.Flags.Freezing.Endpoint
public import Hilbert16.Transfer.Freeze.Clock
public import Hilbert16.Transfer.Side.Comparable

@[expose] public section

/-! Stability of the comparable-rate transfer at all scales
on and above its principal clock. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  {V : L.View bg J r} {I : Type} {S : Cluster.Letters I} {F : Cluster.Family S J}
namespace Comparable
variable (P : Comparable V F)


lemma delta_high : P.Δ = P.E.high r 0 := by
  funext w
  simp [Δ,View.Clock.high]

lemma halo_region [m.NeBot] (ho : T.Inputs bg J K ord) (hs : P.Safe A) (hi : r ≤ i) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e,P.R.Zone (P.slope v.2) (P.Q v.2) := by
  have hp := P.R.pos
  have hk := P.R.kpos
  have ht := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hq := P.D.high_domain ho hs.1 (hs.2.1.trans (half_lt_self P.rate))
  have hd := (hq.pull ht).nearby (P.D.high_gap ho hi P.ρ e)
  have ha := ((P.slope_zero ho).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/8)
  obtain ⟨c,hc,hc'⟩ := exists_between hs.2.2.1
  have hC : 0 < P.ρ/8-P.R.K*c := by rw [lt_div_iff₀ (by positivity)] at hc';linarith
  have hv := ((T.re_large r 0).const_mul_atTop hC).eventually_gt_atTop (1+P.R.K)
  have hE := P.E.high_halo ho hi 0 e
  rw [← P.delta_high] at hE
  filter_upwards [ht.eventually (P.lower ho hs),ht.eventually ((P.diverges ho hs).eventually_gt_atTop 1),
    ht.eventually ha,ht.eventually (P.E.low_real ho hs.1 hc),ht.eventually hv,hd.cone.eventually_gt_atTop (16/F.A),
    hd.large.eventually_gt_atTop (16*P.R.K+2),P.D.high_halo ho hi P.ρ e,hE]
    with v hV hX hS hY hU hL hz hQ hD
  let z := P.Q v.2
  let x := T.eval ord P.Q v.1
  let d := P.Δ v.2
  let y := T.eval ord P.Δ v.1
  have hQ : ‖z-x‖ ≤ 1 := hQ.2
  have hD : ‖d-y‖ ≤ 1 := hD.2
  have h₁ := (Complex.abs_re_le_norm (z-x)).trans hQ
  have h₂ := (Complex.abs_re_le_norm (d-y)).trans hD
  rw [Complex.sub_re,abs_le] at h₁
  rw [Complex.sub_re] at h₂
  change 1 < x.re at hX
  change 16*P.R.K+2 < ‖z‖ at hz
  have hpos : 0 < z.re := by linarith [h₁.1]
  have hn : z ≠ 0 := by intro he; simp [he] at hpos
  have hn' : x ≠ 0 := by intro he; rw [he] at hX;norm_num at hX
  change P.R.Zone (d/z) z
  refine ⟨hpos,?_,?_,?_⟩
  · change P.R.K*‖y/x‖ < 1/8 at hS
    rw [norm_div,← mul_div_assoc,div_lt_iff₀ (norm_pos_iff.mpr hn')] at hS
    rw [norm_div,← mul_div_assoc,div_lt_iff₀ (norm_pos_iff.mpr hn)]
    have ha : ‖d‖ ≤ ‖y‖+1 := by linarith [norm_sub_norm_le d y]
    rw [norm_sub_rev] at hQ
    linarith [mul_le_mul_of_nonneg_left ha hk.le,norm_sub_norm_le x z]
  · rw [div_mul_cancel₀ _ hn]
    change |y.re| < c*T.re r v.1 at hY
    change P.ρ/2*T.re r v.1 ≤ x.re at hV
    have hh : |d.re| ≤ |y.re|+1 := by linarith [abs_sub_abs_le_abs_sub d.re y.re]
    linarith [mul_le_mul_of_nonneg_left hh hk.le,mul_le_mul_of_nonneg_left hY.le hk.le,h₁.1]
  change 16/F.A < z.re/Real.log (2+‖z‖) at hL
  have hl := Real.log_pos (show 1 < 2+‖z‖ by linarith [norm_nonneg z])
  rw [div_lt_div_iff₀ hp hl] at hL
  have hv := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖) < z.re*F.A/16 by linarith)
  rw [Real.exp_log (by positivity)] at hv
  linarith

theorem freezing_value [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hi : r ≤ i) : L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) (fun z _ => ?_) ?_
  · simp only [value,comp_apply,coords,slope,Q,P.delta_high,View.Clock.high_lowerPoint _ hi];rfl
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  let C := ∑' w, F.B.weightOf w
  refine ⟨|C|,?_⟩
  filter_upwards [P.halo_region ho (hs A hA) hi e,ho.band.halo_open i e hJ ho.subset,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hy hu
  refine ⟨P.hol (u := id) hy hv (fun j _ => ?_) analyticAt_snd,
    (P.admits.endpoint hv hy).2.trans (jet_const_cost (le_add_of_nonneg_right hu) C)⟩
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst

end Comparable
end Hilbert16.Flags.Layout
