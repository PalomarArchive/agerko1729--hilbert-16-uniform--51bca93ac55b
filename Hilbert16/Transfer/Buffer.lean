module

public import Hilbert16.Transfer.Summation

@[expose] public section

/-! Separation on the buffered bands and the good collars. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


def re (i : Fin (n+1)) (x : β × ℂ) : ℝ := (T.Z i x).re

lemma log_error (i k) :
    ∀ᶠ x in T.points k (T.sector i), |(T.logScale i x).re - T.val i x| ≤ 1 :=
  (T.here _ _).mono fun x hx => ((T.D x.1).strip _ _ hx.1).real_error

lemma buffer (i k) : ∀ᶠ x in T.points k (T.zone i),
    A * ∑ j ∈ Finset.Iio i, T.re j x ≤ T.re i x := by
  filter_upwards [T.here _ _,(T.val_large i k _).eventually_ge_atTop (2*U+1),
    (T.log_error i k).filter_mono (T.sectors k i)] with x hx hv he
  let D := T.D x.1
  obtain ⟨q,hq,hs⟩ := (D.motion i).buffer _ hx.1
  let z := T.logScale i x
  have hz : 2*q ≤ z.re := by unfold z; linarith [(abs_le.mp he).1,hq.2]
  have hn : 2*q ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hc : 0 ≤ (correction q z).re := (by positivity : 0 ≤ ‖Complex.exp z‖ / (2*‖z‖^(q+1))).trans
    (correction_lower (z := z) (by linarith [hq.1]) (D.zone_sector i hx.1).2.2 hq.1 hn)
  simp only [sideFn,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum] at hs
  change 0 ≤ T.re i x - A * (∑ j ∈ Finset.Iio i,T.re j x) - (correction q z).re at hs
  linarith

lemma re_exp (i k) : ∀ᶠ x in T.points k (T.zone i), Real.exp (T.val i x / 2) ≤ T.re i x := by
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp 4 T.N (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [T.here _ _,h,(T.val_large i k _).eventually_ge_atTop 1] with x hx h hv
  let D := T.D x.1
  let v := T.val i x
  let c := Real.cos (T.logScale i x).im
  have t := D.strip i _ (D.zone_sector i hx.1)
  obtain ⟨q,hq,hb⟩ := (D.motion i).buffer _ hx.1
  have hpoly := t.poly q hq hb
  change 1 ≤ 2*c*v^D.N at hpoly
  rw [(T.common x.1).2] at hpoly
  have hc : 0 ≤ c := by
    have hv' : 0 ≤ v^T.N := pow_nonneg (zero_le_one.trans hv) _
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le hv']
  change 4*v^T.N ≤ Real.exp (1/2*v) at h
  rw [one_div_mul_eq_div] at h
  have ht : 2 ≤ Real.exp (v/2) * c := by linarith only [mul_le_mul_of_nonneg_right h hc,hpoly]
  have hh : Real.exp v / 2 * c ≤ T.re i x := t.amplitude.1
  rw [show Real.exp v = Real.exp (v/2)*Real.exp (v/2) by rw [← Real.exp_add,add_halves]] at hh
  change Real.exp (v/2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (v/2)).le,hh]

lemma re_large (i k) : Tendsto (T.re i) (T.points k (T.zone i)) atTop :=
  tendsto_atTop_mono' _ (T.re_exp i k)
    (Real.tendsto_exp_atTop.comp ((T.val_large i k _).atTop_div_const two_pos))

lemma log_small (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.zone i), (T.logScale i x).re ≤ δ * T.re i x := by
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp (2/δ) 1 (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [h,T.re_exp i k,(T.val_large i k _).eventually_ge_atTop 1,
    (T.log_error i k).filter_mono (T.sectors k i)] with x h he hv hw
  rw [pow_one,one_div_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hd] at h
  linarith only [(abs_le.mp hw).2,h,mul_le_mul_of_nonneg_right he hd.le,hv]

lemma collar_narrow (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.collar i ε), T.re i x ≤ δ * T.modulus i x := by
  have hr := (T.collar_core i k he).trans (T.core_sector _ _ ⟨half_pos he.1,by linarith [he.2]⟩)
  filter_upwards [T.here _ _,T.collar_size i k ε,(T.log_error i k).filter_mono hr,
    (T.val_large i k _).eventually_ge_atTop (6*Real.exp 1/δ)] with x hx hs hw hv
  let D := T.D x.1
  have hu := (T.back _ _).le.trans hx.2
  let d := L.rate (T.a x.1) (T.b x.1) i x.2.re
  have hp : 0 < d := D.rate_pos i hu
  have hv' : T.val i x / 2 ≤ d := (D.logRate i).lower _ hu
  rw [div_le_iff₀ hd] at hv
  have ht : 3 * Real.exp 1 ≤ δ * d := by linarith only [hv,mul_le_mul_of_nonneg_right hv' hd.le]
  have hm : Real.exp (T.val i x) ≤ Real.exp 1 * T.modulus i x := by
    rw [modulus,← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp hw).1]
  refine hs.2.2.trans ?_
  have hh : 3*ε*T.V i x ≤ 3*T.V i x := mul_le_mul_of_nonneg_right (by linarith [he.2]) hs.1
  refine hh.trans ?_
  change 3*(Real.exp (T.val i x)/d) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T.modulus i x from (Real.exp_pos _).le),hm]

end Hilbert16.Flags.Layout.Moving
