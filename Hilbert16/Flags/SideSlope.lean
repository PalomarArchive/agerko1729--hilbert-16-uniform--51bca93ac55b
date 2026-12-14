module

public import Hilbert16.Flags.Side

@[expose] public section

/-!
# Transversality of the side

The leading vertical derivative is the scale times its angular
velocity. The tail and the correction have negligible derivatives
uniformly on the slab, including both sides of the right angle.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

theorem Vertical.slope_bounds (h : Vertical g w F x d) :
    ∀ᶠ p in slab g w, d p.1/2 ≤ (slope F p).im ∧ ‖slope F p‖ ≤ 2*d p.1 := by
  filter_upwards [h.error.bound (by norm_num : (0:ℝ)<1/2), slab_fst.eventually h.pos] with p hp hd
  change ‖slope F p - I * base d p‖ ≤ 1/2 * ‖base d p‖ at hp
  have hh := (abs_im_le_norm _).trans hp
  have he := (norm_sub_norm_le _ _).trans hp
  simp [base, Real.norm_of_nonneg hd.le, abs_le] at hh he
  exact ⟨by linarith, by linarith⟩

theorem sin_middle {θ : ℝ} (hlo : Real.pi/4 ≤ θ) (hhi : θ ≤ 3*Real.pi/4) :
    1/2 ≤ Real.sin θ := by
  have hh : ∀ t : ℝ, Real.pi/4 ≤ t → t ≤ Real.pi/2 → 1/2 ≤ Real.sin t := by
    intro t ht ht'
    refine le_trans ?_ (Real.mul_le_sin (by linarith [Real.pi_pos]) ht')
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    linarith
  by_cases hc : θ ≤ Real.pi/2
  · exact hh θ hlo hc
  rw [← Real.sin_pi_sub]
  exact hh _ (by linarith) (by linarith)

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {δ : ℝ} {R : L.Ray g}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem cZ_bigO (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    sample (R.cZ i) =O[slab g w] base (R.Z i) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h.amplitude hw hb] with p hp
  rw [base, norm_real, Real.norm_of_nonneg (R.Z_pos _ _).le]
  exact hp.2

theorem cZ_deriv (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, HasDerivAt (R.cZ i p.1) (sample (R.cZ i) p * slope (R.P i) p) p.2 :=
  (h.angular _ hw hb).value.diff.mono fun _ hp => hp.hasDerivAt.cexp

theorem cZ_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    slope (R.cZ i) =O[slab g w] base (R.W i) := by
  refine ((h.cZ_bigO hw hb).mul (h.angular _ hw hb).value.slope_bigO).congr' ?_ ?_
  · exact (h.cZ_deriv hw hb).mono fun _ hp => hp.deriv.symm
  · exact Eventually.of_forall fun _ => (ofReal_mul ..).symm

theorem cZ_slope_error (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    (slope (R.cZ i) - sample (R.cZ i) * (I • base (R.D i))) =o[slab g w] base (R.W i) := by
  refine ((h.cZ_bigO hw hb).mul_isLittleO (h.angular _ hw hb).value.error).congr' ?_ ?_
  · filter_upwards [h.cZ_deriv hw hb] with p hp
    simp only [slope, Pi.sub_apply, Pi.mul_apply, hp.deriv, mul_sub]
  · exact Eventually.of_forall fun _ => (ofReal_mul ..).symm

theorem later_deriv (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    ∀ᶠ p in slab g w, HasDerivAt (R.later i A p.1)
      (A * ∑ j ∈ Finset.Iio i, slope (R.cZ j) p) p.2 := by
  have he : ∀ᶠ p in slab g w, ∀ j ∈ Finset.Iio i, DifferentiableAt ℝ (R.cZ j p.1) p.2 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact (h.cZ_deriv (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).mono
        fun _ hp _ => hp.differentiableAt
    exact Eventually.of_forall fun _ hh => (hj (Finset.mem_Iio.mp hh)).elim
  filter_upwards [he] with p hp
  exact (HasDerivAt.fun_sum (u := Finset.Iio i) fun j hj => (hp j hj).hasDerivAt).const_mul _

theorem later_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    slope (R.later i A) =o[slab g w] base (R.W i) := by
  have hh : (∑ j ∈ Finset.Iio i, slope (R.cZ j)) =o[slab g w] base (R.W i) := by
    refine IsLittleO.sum fun j hj => ?_
    have hji := Finset.mem_Iio.mp hj
    exact (h.cZ_slope (hw.mono (h.D_bigO hji.le)) (hb.mono hji.le)).trans_isLittleO
      (Vertical.base_littleO ((h.rates i).W_small (h.rates j) hji))
  refine (hh.const_mul_left (A:ℂ)).congr' ?_ .rfl
  filter_upwards [h.later_deriv hw hb A] with p hp
  rw [Finset.sum_apply]
  exact hp.deriv.symm

theorem correction_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.corr i K p.1) p.2 ∧
      ‖slope (R.corr i K) p‖ ≤ δ*R.W i p.1 := by
  have hv := (h.angular _ hw hb).value
  have hm := hv.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hv.diff, hm, hv.slope_bounds, h.correction_upper hw hb, slab_fst.eventually hv.pos,
    slab_fst.eventually ((R.grows i).1.eventually_ge_atTop (2*U)),
    slab_fst.eventually ((grows_square (R.grows i).1).eventually_ge_atTop (32/δ))]
    with p hp hm hs hc hr hf hf' K hk
  let z := sample (R.P i) p
  have hz : 0 < z.re := zero_lt_one.trans_le hm.1
  have hnorm : K ≤ ‖z‖ := (by linarith [hk.2] : K ≤ R.F i p.1/2).trans hm.2.1
  have hk0 : 0 < K := by linarith [hk.1]
  have he : ‖(1:ℂ)-K/z‖ ≤ 2 := by
    have hn : ‖(K:ℂ)/z‖ ≤ 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hk0.le, div_le_one (hk0.trans_le hnorm)]
      exact hnorm
    have hh := norm_sub_le (1:ℂ) (K/z)
    rw [norm_one] at hh
    linarith
  have hderiv : HasDerivAt (R.corr i K p.1) (sample (R.corr i K) p*(1-K/z)*slope (R.P i) p) p.2 :=
    correction_deriv hp.hasDerivAt hz K
  have hz' := R.Z_pos i p.1
  have hf0 : 0 < R.F i p.1 := by linarith [hk.2]
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [slope, hderiv.deriv, norm_mul, norm_mul]
  calc
    _ ≤ (8*R.Z i p.1/R.F i p.1^2)*2*(2*R.D i p.1) := by
      gcongr
      · exact hc K hk.1
      · exact hs.2
    _ ≤ _ := by
      rw [div_le_iff₀ hd] at hf'
      simp only [W, Pi.mul_apply]
      field_simp
      linarith only [hf']

theorem side_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.side i A K p.1) p.2 ∧
      ‖slope (R.side i A K) p - sample (R.cZ i) p * (I * base (R.D i) p)‖ ≤ δ*R.W i p.1 := by
  have hh := (h.cZ_slope_error hw hb).sub (h.later_slope hw hb A)
  filter_upwards [h.cZ_deriv hw hb, h.later_deriv hw hb A, hh.bound (half_pos hd),
    h.correction_slope hw hb U (half_pos hd), slab_fst.eventually
    ((h.rates i).W_grows.eventually_ge_atTop 0)] with p hi hj he hc hw K hk
  obtain ⟨hc,hc'⟩ := hc K hk
  have hs : HasDerivAt (R.side i A K p.1)
      (slope (R.cZ i) p - slope (R.later i A) p - slope (R.corr i K) p) p.2 :=
    (hi.differentiableAt.hasDerivAt.sub hj.differentiableAt.hasDerivAt).sub hc.hasDerivAt
  refine ⟨hs.differentiableAt, ?_⟩
  rw [show slope (R.side i A K) p = _ from hs.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, base, norm_real,
    Real.norm_of_nonneg hw] at he
  rw [sub_right_comm, sub_right_comm (slope (R.cZ i) p)]
  exact (norm_sub_le ..).trans ((add_le_add he hc').trans_eq (by ring))

theorem side_slope_bounds (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.side i A K p.1) p.2 ∧
      ‖slope (R.side i A K) p‖ ≤ 3*R.W i p.1 ∧
      (Real.pi/4 ≤ R.angle i p → R.angle i p ≤ 3*Real.pi/4 →
        (slope (R.side i A K) p).re ≤ -R.W i p.1 / 4) := by
  have hv := (h.angular _ hw hb).value
  have he := (hv.exp_norm_ratio hw).eventually
    (Icc_mem_nhds (by norm_num : (3:ℝ)/4 < 1) one_lt_two)
  filter_upwards [he, h.side_slope hw hb A U (by norm_num : (0:ℝ)<1/8), slab_fst.eventually hv.pos]
    with p he hh hd K hk
  obtain ⟨hf,hf'⟩ := hh K hk
  have hz := R.Z_pos i p.1
  have hl : 3/4 * R.Z i p.1 ≤ ‖sample (R.cZ i) p‖ := (le_div_iff₀ hz).mp he.1
  have hu : ‖sample (R.cZ i) p‖ ≤ 2 * R.Z i p.1 := (div_le_iff₀ hz).mp he.2
  refine ⟨hf, ?_, fun hlo hhi => ?_⟩
  · have hh := (norm_sub_norm_le _ _).trans hf'
    simp only [norm_mul, norm_I, one_mul, base, norm_real, Real.norm_of_nonneg hd.le, W, Pi.mul_apply]
      at hh ⊢
    linarith only [hh, mul_le_mul_of_nonneg_right hu hd.le, mul_nonneg hz.le hd.le]
  have hsin := sin_middle hlo hhi
  have him : (sample (R.cZ i) p).im = ‖sample (R.cZ i) p‖ * Real.sin (R.angle i p) := by
    simp only [cZ, sample, angle, Complex.exp_im, Complex.norm_exp]
  have hb' : 3/8 * R.Z i p.1 ≤ (sample (R.cZ i) p).im := by
    rw [him]
    linarith only [mul_le_mul hl hsin (by norm_num) (norm_nonneg _)]
  have hh := le_of_abs_le ((abs_re_le_norm _).trans hf')
  simp only [base, sub_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    one_mul, zero_add, sub_zero, zero_sub, W, Pi.mul_apply] at hh ⊢
  linarith only [hh, mul_le_mul_of_nonneg_right hb' hd.le]

end Smooth
end Layout.Ray
end Hilbert16.Flags
