module

public import Hilbert16.Transfer.Rapid.Profile
public import Hilbert16.Transfer.Rapid.Limit
public import Hilbert16.Transfer.Slopes.Reserve

@[expose] public section

/-! The slow angle is small unless the fast height is
polynomially bounded by the slow one. -/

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

lemma slow_poly (C : ℝ) (N : ℕ) : ∀ᶠ x in T.points 0 (T.zone P.s),
    C*T.val P.s x^N < (T.eval ord P.W x).re := by
  have hl := (T.val_large P.s 0 (T.zone P.s)).eventually
    (Defects.poly_exp (2*(C+1)/P.σ) N (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hl,T.re_exp P.s 0,P.E.shape h P.lt.le hs.1 P.slow hs.2.2.1,
    (T.val_large P.s 0 _).eventually_gt_atTop 0] with x hx hp hv hz
  rw [one_div_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ P.slow] at hx
  have hh := hv.lower
  rw [← T.radial] at hh
  change _ ≤ (T.eval ord P.W x).re at hh
  linarith only [hh,hx,mul_le_mul_of_nonneg_right hp P.slow.le,pow_pos hz N]

lemma slow_mod : ∀ᶠ x in T.points 0 (T.zone P.s),
    ‖T.eval ord P.W x‖ ≤ Real.exp (2*T.val P.s x) := by
  filter_upwards [(T.log_error P.s 0).filter_mono (T.sectors 0 P.s),
    P.E.shape h P.lt.le hs.1 P.slow hs.2.2.1,(T.val_large P.s 0 _).eventually_ge_atTop (2*P.σ+1)] with x he hv hx
  refine hv.hi.trans ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*P.σ)] : 2*P.σ ≤ Real.exp (2*P.σ)) hv.size.le).trans ?_)
  rw [Moving.modulus,← Real.exp_add,Real.exp_le_exp]
  linarith [(abs_le.mp he).2]

omit hs in
lemma short_angle : ∀ᶠ x in T.points 0 (T.zone P.s),
    T.breadth P.s x ≤ 1/16 → |(T.eval ord P.W x).im| ≤ ‖T.eval ord P.W x‖/4 := by
  have ht := P.E.high_tends (ρ := P.σ) (s := P.s) h
  have hd := (Complex.continuous_im.continuousAt.abs.tendsto.comp ht).eventually_lt (ht.norm.div_const 8)
    (by simp only [Complex.ofReal_im,abs_zero,Complex.norm_real,Real.norm_of_nonneg P.slow.le]; linarith [P.slow])
  filter_upwards [hd,(T.phase_range P.s 0).filter_mono (T.sectors 0 _)] with x hx hv hu
  let z := T.Z P.s x
  let w := T.eval ord P.W x/z
  change |w.im| < ‖w‖/8 at hx
  have hg : |z.im| ≤ ‖z‖/8 := by
    have hb : |Real.sin (T.logScale P.s x).im| ≤ 1/8 := by
      linarith [Real.abs_sin_le_abs (x := (T.logScale P.s x).im),hv.2]
    change |(Complex.exp _).im| ≤ ‖Complex.exp _‖/8
    rw [Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),Complex.norm_exp]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)
  rw [show T.eval ord P.W x=w*z from (div_mul_cancel₀ _ (Complex.exp_ne_zero _)).symm,Complex.mul_im,norm_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul (Complex.abs_re_le_norm w) hg (abs_nonneg _) (norm_nonneg _),
    mul_le_mul hx.le (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity)]

omit h hs [m.NeBot] in
lemma broad_angle : ∀ᶠ x in T.points 0 (T.zone r),
    1/16 ≤ T.breadth P.s x → T.val r x ≤ 64*T.val P.s x^2 := by
  filter_upwards [T.here _ _] with x hx hv
  let d := T.D x.1
  have hu := (T.back _ _).le.trans hx.2
  have he : |x.2.im| *T.speed r x ≤ 2 := (d.zone_sector r hx.1).2.1
  rw [T.breadth_eq] at hv
  have hb := mul_le_mul_of_nonneg_right he (show 0 ≤ T.speed P.s x from (d.rate_pos _ hu).le)
  have hc := mul_le_mul_of_nonneg_right hv (show 0 ≤ T.speed r x from (d.rate_pos _ hu).le)
  have hl : T.val r x/2 ≤ T.speed r x := (d.logRate r).lower _ hu
  have hr : T.speed P.s x ≤ T.val P.s x^2 := (d.logRate P.s).upper_sq hu
  linarith only [hl,hr,hb,hc]

end SmallSlope
end Hilbert16.Flags.Layout

