module

public import Hilbert16.Flags.Correction

@[expose] public section

/-!
# The buffered side function

Its real part has opposite signs on the good contour and at
the right angle. Its positive locus in the sector has a common
buffer for a whole range of exponents.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

/-- The function of Definition 4.21, in increasing order of scale. -/
def sideFn (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A K : ℝ) (s : ℂ) :=
  Complex.exp (L.path a b i s) -
    A * ∑ j ∈ Finset.Iio i, Complex.exp (L.path a b j s) - correction K (L.path a b i s)

theorem sideFn_analytic {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {s : ℂ}
    (ha : ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) s) (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    AnalyticAt ℂ (L.sideFn a b i A K) s := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (analyticAt_const.mul (Finset.analyticAt_fun_sum _
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub ((correction_analytic hp K).comp hi)

namespace Ray

variable {L} {g : Filter β} {i j : Fin (n+1)} {w : β → ℝ} {ε A U : ℝ} (R : L.Ray g)

def later (i : Fin (n+1)) (A : ℝ) : VPath β :=
  fun a v => A * ∑ j ∈ Finset.Iio i, R.cZ j a v

def side (i : Fin (n+1)) (A K : ℝ) : VPath β :=
  fun a v => L.sideFn (R.anchor a) (R.test a) i A K (point (R.height a) v)

theorem side_eq (i : Fin (n+1)) (A K : ℝ) :
    R.side i A K = R.cZ i - R.later i A - R.corr i K := rfl

theorem later_re (i : Fin (n+1)) (A : ℝ) (p : β × ℝ) :
    (sample (R.later i A) p).re = A * ∑ j ∈ Finset.Iio i, R.realZ j p := by
  simp [sample, later, realZ]

theorem side_re (i : Fin (n+1)) (A K : ℝ) (p : β × ℝ) :
    (sample (R.side i A K) p).re =
      R.realZ i p - (sample (R.later i A) p).re - (sample (R.corr i K) p).re := rfl

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem later_nonneg (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, ∀ j < i, 0 ≤ R.realZ j p := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j < i
  · exact (R.realZ_nonneg.filter_mono (h.sector_le hj hw hb)).mono fun _ hr _ => hr
  exact Eventually.of_forall fun _ he => (hj he).elim

theorem later_sum_nonneg (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, 0 ≤ ∑ j ∈ Finset.Iio i, R.realZ j p :=
  (h.later_nonneg hw hb).mono fun _ he => Finset.sum_nonneg fun _ hj => he _ (Finset.mem_Iio.mp hj)

theorem later_small (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    (fun p => (sample (R.later i A) p).re) =o[R.inside w i ε] R.realZ i := by
  have hr : (∑ j ∈ Finset.Iio i, R.realZ j) =o[R.inside w i ε] R.realZ i :=
    IsLittleO.sum (fun _ hj => h.inside_order (Finset.mem_Iio.mp hj) he hw hb)
  refine (hr.const_mul_left A).congr_left fun p => ?_
  rw [R.later_re, Finset.sum_apply]

theorem correction_small (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in R.inside w i ε, ∀ K : ℝ, 2 ≤ K →
      ‖sample (R.corr i K) p‖ ≤ δ * R.realZ i p := by
  have hm : R.inside w i ε ≤ slab g w := inf_le_left.trans inf_le_left
  have hh := (h.rates i).logRate.upper.bound (by positivity : 0 < δ*ε/16)
  filter_upwards [(h.correction_upper hw hb).filter_mono hm, h.inside_lower hw hb,
    R.inside_fst.eventually hh, R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0),
    R.inside_fst.eventually ((R.grows i).1.eventually_gt_atTop 0)] with p hp hl hh hr hf K hk
  rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (sq_nonneg _)] at hh
  refine (hp K hk).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl hd.le))
  have hz := R.Z_pos i p.1
  unfold V
  field_simp
  linarith only [hh]

/-- Positive with a large margin everywhere on and below the good contour. -/
theorem side_inside (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    ∀ᶠ p in R.inside w i ε, ∀ K : ℝ, 2 ≤ K →
      0 < R.realZ i p / 2 ∧ R.realZ i p / 2 ≤ (sample (R.side i A K) p).re := by
  have hd : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [(h.later_small he hw hb A).bound hd, h.correction_small he hw hb hd,
    h.inside_lower hw hb, R.inside_fst.eventually ((h.V_grows i).eventually_gt_atTop 0)]
    with p hp hc hl hv K hk
  have hh : 0 < R.realZ i p := (mul_pos (half_pos he) hv).trans_le hl
  rw [Real.norm_of_nonneg hh.le] at hp
  rw [R.side_re]
  refine ⟨half_pos hh, ?_⟩
  linarith only [le_of_abs_le hp, le_of_abs_le ((Complex.abs_re_le_norm _).trans (hc K hk))]

theorem side_right (hw : Width g w (R.D i)) (hb : R.Controlled w i) (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ p in R.sector w i, |R.angle i p| = Real.pi/2 → ∀ K ∈ Icc 2 U,
      (sample (R.side i A K) p).re ≤ -R.margin i U p.1 ∧ -R.margin i U p.1 < 0 := by
  filter_upwards [h.later_sum_nonneg hw hb, h.correction_buffer hw hb U] with p hp hc ht K hk
  rw [R.side_re, R.realZ_eq, ← Real.cos_abs, ht, Real.cos_pi_div_two, mul_zero, R.later_re]
  exact ⟨by linarith only [mul_nonneg ha hp, (hc K hk).2], neg_neg_of_pos (hc K hk).1⟩

/-- Proposition 4.23(ii), with the common top-level margin in Lemma 4.24(i). -/
theorem side_buffer (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, 0 ≤ (sample (R.side i A K) p).re →
      A * (∑ j ∈ Finset.Iio i, R.realZ j p) + R.margin i U p.1 ≤ R.realZ i p := by
  filter_upwards [h.correction_buffer hw hb U] with p hp K hk he
  rw [R.side_re, R.later_re] at he
  linarith only [(hp K hk).2, he]

/-- Monotonicity with a quantitative margin for going to an outer exponent. -/
theorem side_margin (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U V : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc K V, ∀ A A' : ℝ, A' ≤ A →
      (K'-K)/(1+2*(K'-K)) * R.margin i U p.1 + (sample (R.side i A K) p).re ≤
        (sample (R.side i A' K') p).re := by
  filter_upwards [h.later_sum_nonneg hw hb, h.correction_buffer hw hb U,
    h.correction_drop hw hb V] with p hp hc hd K hk K' hk' A A' ha
  have hδ : 0 ≤ K' - K := sub_nonneg.mpr hk'.1
  have hq : 0 ≤ (K'-K)/(1+2*(K'-K)) := by positivity
  have hh := (mul_le_mul_of_nonneg_left (hc K hk).2 hq).trans (hd _ _ hk.1 hk'.1 hk'.2)
  rw [R.side_re, R.side_re, R.later_re, R.later_re]
  linarith only [hh, mul_le_mul_of_nonneg_right ha hp]

end Smooth
end Ray
end Hilbert16.Flags.Layout
