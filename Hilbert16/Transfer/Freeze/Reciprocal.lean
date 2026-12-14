module

public import Hilbert16.Transfer.Freeze.Zone
public import Hilbert16.Transfer.Freeze.Rapid
public import Hilbert16.Transfer.Rapid.Value

@[expose] public section

/-! The two angular alternatives for the true reciprocal-rate
endpoint on a perturbed outer band. -/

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

open Cluster.Rapid
variable {I' : Type*} {D' : Cluster.Letters I'} {F' : Cluster.Family D' J} {C : ℝ}
  (h : T.Inputs bg J K ord) (hs : P.Safe A) (hi : r ≤ i) (e : ℝ)
include h hs hi

omit hs in
lemma short_halo : ∀ᶠ v in T.halo ord i e,
    T.breadth P.s v.1 ≤ 1/16 → |(P.W v.2).im| ≤ ‖P.W v.2‖/4 := by
  have ht := P.E.halo_high_tends (ρ := P.σ) h (P.lt.le.trans hi) e
  have hd := (Complex.continuous_im.continuousAt.abs.tendsto.comp ht).eventually_lt (ht.norm.div_const 8)
    (by simp only [Complex.ofReal_im,abs_zero,Complex.norm_real,Real.norm_of_nonneg P.slow.le]; linarith [P.slow])
  have hg := (T.halo_zone ord i e).mono_right ((T.zone_le (P.lt.le.trans hi) 0).trans (T.sectors 0 _))
  filter_upwards [hd,hg.eventually (T.phase_range P.s 0)] with v hx hv hu
  
  let z := T.Z P.s v.1
  let w := P.W v.2/z
  change |w.im| < ‖w‖/8 at hx
  have hg : |z.im| ≤ ‖z‖/8 := by
    have hb : |Real.sin (T.logScale P.s v.1).im| ≤ 1/8 := by
      linarith [Real.abs_sin_le_abs (x := (T.logScale P.s v.1).im),hv.2]
    change |(Complex.exp _).im| ≤ ‖Complex.exp _‖/8
    rw [Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),Complex.norm_exp]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)
  rw [show P.W v.2=w*z from (div_mul_cancel₀ _ (Complex.exp_ne_zero _)).symm,Complex.mul_im,norm_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul (Complex.abs_re_le_norm w) hg (abs_nonneg _) (norm_nonneg _),
    mul_le_mul hx.le (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity)]


lemma angle_halo (hC : 0 < C) : ∀ᶠ v in T.halo ord i e,
    let c := P.slope v.2
    ‖c⁻¹‖/2 < |(c⁻¹).im| ∨ (0 < (c⁻¹).re ∧ C*T.val P.s v.1*‖c⁻¹‖ < (P.Q v.2).re) := by
  have hp := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hu := P.lt.le.trans hi
  filter_upwards [large_halo h hs hi e,slow_halo h hs hi e,good_halo h hs hi e,
    hp.eventually (P.broad_angle (T := T)),short_halo h hi e,halo_slow_poly h hs hu e (4*C) 1,
    halo_slow_poly h hs hu e (8*C*64^T.N) (2*T.N+1),hp.eventually (T.here _ _),
    hp.eventually ((T.val_large P.s 0 _).eventually_gt_atTop 0),hp.eventually ((T.val_large r 0 _).eventually_gt_atTop 0)]
    with v hq hw hg hb ha ht hN hx hs₀ hr₀
  have hm : P.slope v.2*P.Q v.2=P.W v.2 := div_mul_cancel₀ _ hq.ne
  
  let c := P.slope v.2
  let z := P.Q v.2
  let w := P.W v.2
  change c*z=w at hm
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr (div_ne_zero hw.ne hq.ne)
  have he : ‖c‖*‖z‖=‖w‖ := by rw [← norm_mul,hm]
  rcases lt_or_ge (‖c‖/2) |c.im| with hv|hv
  · left
    rw [reciprocal_im,norm_inv,lt_div_iff₀ (pow_pos hn _)]
    change ‖c‖⁻¹/2 * ‖c‖^2 < |c.im|
    rwa [show ‖c‖⁻¹/2 * ‖c‖^2=‖c‖/2 by field_simp]
  right
  refine ⟨by rw [reciprocal_re]; exact div_pos ((half_pos hn).trans_le (good_side hg hv)) (pow_pos hn _),?_⟩
  rw [norm_inv,← div_eq_mul_inv,div_lt_iff₀ hn]
  have hh := (le_abs_self w.re).trans (Complex.abs_re_le_norm w)
  rcases le_total (T.breadth P.s v.1) (1/16) with hs|hs
  · have h₀ := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw.first] at h₀
    have hu := congrArg Complex.re hm
    rw [Complex.mul_re] at hu
    rw [pow_one] at ht
    have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self c.re).trans (Complex.abs_re_le_norm c)) hq.first.le
    have h₂ := ((neg_le_abs (c.im*z.im)).trans_eq (abs_mul _ _)).trans
      (mul_le_mul hv (Complex.abs_im_le_norm z) (abs_nonneg _) (half_pos hn).le)
    dsimp only [c,w,z] at *
    linarith only [h₀,h₁,h₂,ha hs,ht,hh,hu,he]
  let D := T.D v.1.1
  have hpoly := (D.strip r _ (D.zone_sector _ hx.1)).poly p D.exponent (D.zone_buffer hx.1)
  change 1 ≤ 2*T.cosine r v.1*T.val r v.1^D.N at hpoly
  rw [(T.common v.1.1).2] at hpoly
  have hd := (le_div_iff₀ hq.norm_pos).mp hq.direction.1
  have hl : ‖z‖ ≤ 8*T.val r v.1^T.N*z.re := by
    dsimp only [z]
    linarith only [mul_le_mul_of_nonneg_right hpoly hq.norm_pos.le,
      mul_le_mul_of_nonneg_left hd (pow_nonneg hr₀.le T.N)]
  have hi := pow_le_pow_left₀ hr₀.le (hb hs) T.N
  have hu : 8*T.val r v.1^T.N*(C*T.val P.s v.1) < ‖w‖ := by
    refine lt_of_le_of_lt ?_ (hN.trans_le hh)
    rw [mul_pow,← pow_mul] at hi
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hi (mul_pos hC hs₀).le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*T.val r v.1^T.N by positivity)
  change _ < 8*T.val r v.1^T.N*(z.re*‖c‖)
  linarith only [hu,he,mul_le_mul_of_nonneg_right hl hn.le]


theorem reciprocal_halo (hC : 0 < C) : ∀ᶠ v in T.halo ord i e,
    ∃ H,Cluster.Rapid.Zone C H (P.slope v.2)⁻¹ (P.W v.2) := by
  let D := 16/C
  have hD : 0 < D := by unfold D; positivity
  have hu := P.lt.le.trans hi
  filter_upwards [angle_halo h hs hi e hD,large_halo h hs hi e,slow_halo h hs hi e,halo_slow_mod h hs hu e,
    halo_slow_poly h hs hu e D 1,(T.halo_zone ord i e).eventually ((T.val_large P.s 0 _).eventually_gt_atTop 0)]
    with v hx hq hs hw hp hv
  have he : (P.slope v.2)⁻¹*P.W v.2=P.Q v.2 := by rw [slope,inv_div];exact div_mul_cancel₀ _ hs.ne
  rw [pow_one] at hp
  refine ⟨D*T.val P.s v.1,mul_pos hD hv,hw.trans_lt (Real.exp_lt_exp.mpr ?_),hp,by rw [he]; exact hq.first,by rwa [he]⟩
  rw [show D*T.val P.s v.1*C/4=4*T.val P.s v.1 by unfold D;field_simp;ring]
  linarith

omit h hs hi [m.NeBot] in
theorem freezing_rapidValue [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (S : Scheme F' P.R.ω)
    (hs : ∀ A ≥ M,P.SafeBook A) (hi : r ≤ i) : L.FreezingOn M bg J i (P.rapidValue S) := by
  refine FreezingOn.of_halo (G := P.rapidValue S) ?_ ?_
  · intro z _
    unfold rapidValue Q W
    simp only [P.D.high_lowerPoint hi,P.E.high_lowerPoint (P.lt.le.trans hi)]
    rfl
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ⟨|∑' w,F'.B.weightOf w|,?_⟩
  filter_upwards [reciprocal_halo h (hs A hA).1.1 hi e F'.B.pos,h.band.halo_open i e F.openJ h.subset,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hy hp
  obtain ⟨u,hu⟩ := hv
  refine ⟨P.rapid_hol S (u := id) hy hu (fun j _ => ?_) analyticAt_snd,
    (P.rapid_bound S hu hy).trans (Gevrey.constant_exp _ (by linarith))⟩
  exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst

end Hilbert16.Flags.Layout.SmallSlope
