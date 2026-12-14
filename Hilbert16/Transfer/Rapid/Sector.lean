module

public import Hilbert16.Transfer.Rapid.Height

@[expose] public section

/-! Sector estimates for the reciprocal ratio, including
the case when the two angular speeds are comparable. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {S : Scheme F' P.R.ω} {C D : ℝ}

variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

lemma rapid_mul : ∀ᶠ x in T.points 0 (T.zone r),
    (T.eval ord P.slope x)⁻¹*T.eval ord P.W x=T.eval ord P.Q x := by
  filter_upwards [P.slowShape h hs] with x hx
  change (_ / _)⁻¹ * _ = _
  rw [inv_div]
  exact div_mul_cancel₀ _ hx.ne

lemma rapid_strong : ∀ᶠ x in T.points 0 (T.zone r),
    4 < ((T.eval ord P.slope x)⁻¹).re ∨ 4 < |((T.eval ord P.slope x)⁻¹).im| := by
  filter_upwards [P.slowShape h hs,P.largeShape h hs,P.good h] with x hw hq hc
  exact strong_inverse hc (div_ne_zero hw.ne hq.ne)

lemma rapid_angle (hC : 0 < C) : ∀ᶠ x in T.points 0 (T.zone r),
    let c := T.eval ord P.slope x
    ‖c⁻¹‖/2 < |(c⁻¹).im| ∨ (0 < (c⁻¹).re ∧ C*T.val P.s x*‖c⁻¹‖ < (T.eval ord P.Q x).re) := by
  have hl := T.zone_le P.lt.le 0
  filter_upwards [P.largeShape h hs,P.slowShape h hs,P.ratio_mul h hs,P.good h,P.broad_angle,
    (P.short_angle h).filter_mono hl,(P.slow_poly h hs (4*C) 1).filter_mono hl,
    (P.slow_poly h hs (8*C*64^T.N) (2*T.N+1)).filter_mono hl,T.here _ _,
    (T.val_large P.s 0 _).eventually_gt_atTop 0,(T.val_large r 0 _).eventually_gt_atTop 0] with x hq hw hm hg hb ha ht hN hx hs₀ hr₀
  let c := T.eval ord P.slope x
  let z := T.eval ord P.Q x
  let w := T.eval ord P.W x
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
  rcases le_total (T.breadth P.s x) (1/16) with hs|hs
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
  let D := T.D x.1
  have hpoly := (D.strip r _ (D.zone_sector _ hx.1)).poly p D.exponent (D.zone_buffer hx.1)
  change 1 ≤ 2*T.cosine r x*T.val r x^D.N at hpoly
  rw [(T.common x.1).2] at hpoly
  have hd := (le_div_iff₀ hq.norm_pos).mp hq.direction.1
  have hl : ‖z‖ ≤ 8*T.val r x^T.N*z.re := by
    dsimp only [z]
    linarith only [mul_le_mul_of_nonneg_right hpoly hq.norm_pos.le,
      mul_le_mul_of_nonneg_left hd (pow_nonneg hr₀.le T.N)]
  have hi := pow_le_pow_left₀ hr₀.le (hb hs) T.N
  have hu : 8*T.val r x^T.N*(C*T.val P.s x) < ‖w‖ := by
    refine lt_of_le_of_lt ?_ (hN.trans_le hh)
    rw [mul_pow,← pow_mul] at hi
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hi (mul_pos hC hs₀).le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*T.val r x^T.N by positivity)
  change _ < 8*T.val r x^T.N*(z.re*‖c‖)
  linarith only [hu,he,mul_le_mul_of_nonneg_right hl hn.le]

theorem rapid_zone (hC : 0 < C) : ∀ᶠ x in T.points 0 (T.zone r),
    ∃ H, Zone C H (T.eval ord P.slope x)⁻¹ (T.eval ord P.W x) := by
  let D := 12/C
  have hD : 0 < D := by unfold D; positivity
  have hl := T.zone_le P.lt.le 0
  filter_upwards [P.rapid_angle h hs hD,P.rapid_mul h hs,P.largeShape h hs,
    (P.slow_mod h hs).filter_mono hl,(P.slow_poly h hs D 1).filter_mono hl,
    (T.val_large P.s 0 _).eventually_gt_atTop 0] with x hx he hq hw hp hv
  rw [pow_one] at hp
  refine ⟨D*T.val P.s x,mul_pos hD hv,hw.trans_lt (Real.exp_lt_exp.mpr ?_),hp,by rw [he]; exact hq.first,by rwa [he]⟩
  rw [show D*T.val P.s x*C/4=3*T.val P.s x by unfold D; field_simp; ring]
  linarith

end SmallSlope
end Hilbert16.Flags.Layout

