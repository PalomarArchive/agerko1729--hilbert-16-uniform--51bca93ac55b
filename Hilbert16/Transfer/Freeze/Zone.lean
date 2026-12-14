module

public import Hilbert16.Transfer.Freeze.Shape
public import Hilbert16.Transfer.Freeze.Slow
public import Hilbert16.Transfer.Freeze.Weight

@[expose] public section

/-! The true endpoint and its complex neighbourhood preserve the
cone and the angular comparisons at all outer levels. -/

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

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) (hi : r ≤ i) (e : ℝ)
include h hs hi

lemma large_halo : ∀ᶠ v in T.halo ord i e,View.Clock.Shape P.ρ (T.modulus r v.1) (T.cosine r v.1) (P.Q v.2) :=
  P.D.halo_shape h hi e le_rfl hs.1 P.rate hs.2.1

lemma slow_halo : ∀ᶠ v in T.halo ord i e,View.Clock.Shape P.σ (T.modulus P.s v.1) (T.cosine P.s v.1) (P.W v.2) :=
  P.E.halo_shape h (P.lt.le.trans hi) e P.lt.le hs.1 P.slow hs.2.2.1

lemma good_halo : ∀ᶠ v in T.halo ord i e,P.R.Good (P.slope v.2) := by
  let U := fun v : Ambient β Y n => (P.W v.2/T.Z P.s v.1)/(P.Q v.2/T.Z r v.1)
  have ht : Tendsto U (T.halo ord i e) (𝓝 ((P.σ/P.ρ:ℝ):ℂ)) := by
    rw [Complex.ofReal_div]
    exact (P.E.halo_high_tends h (P.lt.le.trans hi) e).div (P.D.halo_high_tends h hi e) (by simp [P.rate.ne'])
  have hl := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  let V := fun v : Ambient β Y n => T.Z P.s v.1 / T.Z r v.1
  have hf : ∀ᶠ v in T.halo ord i e,U v * V v = P.slope v.2 := by
    filter_upwards [large_halo h hs hi e] with v hv
    have hu : T.Z P.s v.1 ≠ 0 := Complex.exp_ne_zero _
    have hr : T.Z r v.1 ≠ 0 := Complex.exp_ne_zero _
    unfold U V slope;field_simp
  have hh := ht.mul ((P.ratio_zero (ord := ord)).comp hl)
  rw [mul_zero] at hh
  have hh : Tendsto (fun v => P.slope v.2) (T.halo ord i e) (𝓝 0) := hh.congr' hf
  have hu := div_pos P.slow P.rate
  have he := (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually_const_lt hu
  have hd := (Complex.continuous_im.continuousAt.abs.tendsto.comp ht).eventually_lt (ht.norm.div_const 8)
    (by simp only [Complex.ofReal_im,abs_zero,Complex.norm_real,Real.norm_of_nonneg hu.le]; exact div_pos hu (by norm_num))
  have ha := (hh.norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/8)
  filter_upwards [ha,he,hd,hl.eventually ((T.tilt_pos P.lt 0).filter_mono (T.sectors 0 r)),hf] with x ha he hd hv hf
  refine ⟨ha,?_⟩
  let u := U x
  let v := V x
  change 0 < u.re at he
  change |u.im| < ‖u‖/8 at hd
  change 0 ≤ v.re at hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  rw [← hf]
  change -‖u*v‖/8 < (u*v).re
  rw [norm_mul,Complex.mul_re]
  have he' := (le_abs_self (u.im*v.im)).trans_eq (abs_mul _ _)
  linarith [mul_nonneg he.le hv,mul_lt_mul_of_pos_right hd hv',
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg u.im)]

lemma spread_halo : ∀ᶠ v in T.halo ord i e,P.R.K*(P.W v.2).re < (P.Q v.2).re/4 := by
  have hl := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hn : ∀ᶠ x in T.points 0 (T.zone r),∀ j ∈ Finset.Iio r,0 ≤ T.re j x :=
    (eventually_all_finset _).mpr fun j hj =>
      ((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.zone_le (Finset.mem_Iio.mp hj).le 0)
  filter_upwards [large_halo h hs hi e,slow_halo h hs hi e,hl.eventually (T.buffer _ _),hl.eventually hn] with v hz hw hb hn
  have he : A*T.re P.s v.1 ≤ T.re r v.1 :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum hn (Finset.mem_Iio.mpr P.lt)) hs.1.le).trans hb
  have ht := hz.lower
  have hh := hw.upper
  rw [← T.radial] at ht hh
  have hv : 0 < T.re P.s v.1 := by rw [T.radial]; exact mul_pos hw.size hw.phase
  linarith only [ht,mul_lt_mul_of_pos_right hs.2.2.2 hv,mul_le_mul_of_nonneg_left he P.rate.le,
    mul_le_mul_of_nonneg_left hh P.R.kpos.le]

lemma large_exp_halo {d : ℝ} (hd : 0 < d) :
    ∀ᶠ v in T.halo ord i e,‖P.Q v.2‖ < Real.exp (d*(P.Q v.2).re) := by
  have hl := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  filter_upwards [P.D.high_halo h hi P.ρ e,hl.eventually ((P.diverges h hs).eventually_ge_atTop 2),
    hl.eventually ((P.domain h hs).cone.eventually_gt_atTop (2/d))] with v hv hz ht
  let w := P.Q v.2
  let z := T.eval ord P.Q v.1
  have hw : ‖w-z‖ ≤ 1 := hv.2
  have hh := (Complex.abs_re_le_norm _).trans hw
  change |w.re - z.re| ≤ 1 at hh
  change 2 ≤ z.re at hz
  change 2/d < z.re/Real.log (2+‖z‖) at ht
  change ‖w‖ < Real.exp (d*w.re)
  have hr : z.re ≤ 2*w.re := by linarith [neg_le_of_abs_le hh]
  rw [div_lt_div_iff₀ hd (Real.log_pos (by linarith [norm_nonneg z]))] at ht
  have hu : Real.log (2+‖z‖) < d*w.re := by linarith [mul_le_mul_of_nonneg_left hr hd.le]
  rw [Real.log_lt_iff_lt_exp (by positivity)] at hu
  linarith [norm_sub_norm_le w z]

theorem region_halo : ∀ᶠ v in T.halo ord i e,P.R.Zone F.A ((P.Q v.2).re/32) (P.slope v.2) (P.Q v.2) := by
  have hp := F.B.pos
  have hl := (T.halo_zone ord i e).mono_right ((T.zone_le hi 0).trans (T.sectors 0 r))
  filter_upwards [large_halo h hs hi e,slow_halo h hs hi e,spread_halo h hs hi e,
    hl.eventually (T.cosine_order P.lt 0),good_halo h hs hi e,large_exp_halo h hs hi e (d := F.A/128) (by positivity)]
    with v hv hw he ht hc hd
  have hh := hv.angle hw (H := 1/16) (by norm_num) (by linarith [ht.2])
  have hm : P.slope v.2*P.Q v.2=P.W v.2 := div_mul_cancel₀ _ hv.ne
  change 1/16*(P.Q v.2).re*‖P.slope v.2‖ ≤ _ at hh
  refine ⟨hc,by linarith [hv.first],by linarith [hv.first],?_,by rwa [hm],?_⟩
  · rw [hm]; linarith [hw.first]
  rw [show (P.Q v.2).re/32*F.A/4=F.A/128*(P.Q v.2).re by ring]
  exact hd

omit h hs hi [m.NeBot] in
theorem freezing_value [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hs : ∀ A ≥ M,P.SafeBook A) (hi : r ≤ i) :
    L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) ?_ ?_
  · intro z _
    unfold value coords slope Q W
    simp only [comp_apply,P.D.high_lowerPoint hi,P.E.high_lowerPoint (P.lt.le.trans hi)]
    rfl
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ⟨|∑' w,F.B.weightOf w|,?_⟩
  have hs := (hs A hA).1.1
  filter_upwards [region_halo h hs hi e,large_halo h hs hi e,h.band.halo_open i e F.openJ h.subset,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hz hy hp
  have hQ := P.D.high_analytic (z := v.2) hy r P.ρ
  have hW := P.E.high_analytic (z := v.2) hy P.s P.σ
  have hh := P.admits.endpoint hv hy
  exact ⟨hh.1.comp_of_eq (((hW.div hQ hz.ne).prod hQ).prod analyticAt_snd) rfl,
    hh.2.trans (Gevrey.constant_exp _ (by linarith))⟩

end Hilbert16.Flags.Layout.SmallSlope
