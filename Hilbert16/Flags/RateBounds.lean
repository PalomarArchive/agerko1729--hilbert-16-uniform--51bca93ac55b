module

public import Hilbert16.Flags.Differentiation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Real first-order growth estimates

For the cosines at the sides it suffices to use a subquadratic upper
bound, in addition to the lower logarithmic derivative bound. This
upper bound is preserved even by a cap whose two terms are of very
different sizes.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {x y z d e : β → ℝ}

abbrev square (x : β → ℝ) := fun a => x a ^ 2

theorem square_bigO (h : x =O[g] y) : square x =O[g] square y := h.pow 2

theorem sq_exp_littleO (hx : Tendsto x g atTop) : square x =o[g] (Real.exp ∘ x) :=
  (Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto hx

theorem controls_of_remainder {c : ℝ} (hc : 0 < c) (hy : Tendsto y g atTop)
    (hr : (x - c • y) =o[g] y) :
    (∀ᶠ a in g, c/2 * y a ≤ x a ∧ x a ≤ 2*c * y a) ∧ y =O[g] x := by
  have h : ∀ᶠ a in g, c/2 * y a ≤ x a ∧ x a ≤ 2*c * y a := by
    filter_upwards [hy.eventually_gt_atTop 0, hr.bound (half_pos hc)] with a ha hb
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha] at hb
    obtain ⟨h1, h2⟩ := abs_le.mp hb
    constructor <;> linarith [mul_pos hc ha]
  refine ⟨h, IsBigO.of_bound (c/2)⁻¹ ?_⟩
  filter_upwards [hy.eventually_gt_atTop 0, h] with a ha hb
  rw [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ((mul_pos (half_pos hc) ha).trans_le hb.1).le]
  exact (le_inv_mul_iff₀ (half_pos hc)).mpr hb.1

structure RateBounds (g : Filter β) (x d : β → ℝ) : Prop where
  grows : Tendsto x g atTop
  lower : ∀ᶠ a in g, x a / 2 ≤ d a
  upper : d =o[g] square x

namespace RateBounds

theorem rate_grows (h : RateBounds g x d) : Tendsto d g atTop :=
  tendsto_atTop_mono' g h.lower (h.grows.atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem rate_lt_exp (h : RateBounds g x d) : d =o[g] (Real.exp ∘ x) :=
  h.upper.trans (sq_exp_littleO h.grows)

theorem self (h : Tendsto x g atTop) : RateBounds g x x :=
  ⟨h, (h.eventually_gt_atTop 0).mono (fun _ h => half_le_self h.le), littleO_square h⟩

theorem congr_rate (h : RateBounds g x d) (he : d =ᶠ[g] e) : RateBounds g x e :=
  ⟨h.grows, (h.lower.and he).mono (fun _ h => h.2 ▸ h.1), h.upper.congr' he .rfl⟩

theorem add (h : RateBounds g x d) (k : RateBounds g y e) : RateBounds g (x+y) (d+e) := by
  have hx : x =O[g] (x+y) :=
    bigO_of_eventuallyLE h.grows ((k.grows.eventually_ge_atTop 0).mono fun _ h => le_add_of_nonneg_right h)
  have hy : y =O[g] (x+y) :=
    bigO_of_eventuallyLE k.grows ((h.grows.eventually_ge_atTop 0).mono fun _ h => le_add_of_nonneg_left h)
  refine ⟨h.grows.atTop_add_atTop k.grows, ?_,
    (h.upper.trans_isBigO (square_bigO hx)).add (k.upper.trans_isBigO (square_bigO hy))⟩
  filter_upwards [h.lower, k.lower] with a ha hb
  simpa [add_div] using add_le_add ha hb

theorem dependent {c : ℝ} (hc : 0 < c) (h : RateBounds g y e)
    (hx : (x - c • (Real.exp ∘ y)) =o[g] (Real.exp ∘ y))
    (hd : (d - c • ((Real.exp ∘ y) * e)) =o[g] ((Real.exp ∘ y) * e)) : RateBounds g x d := by
  let z := Real.exp ∘ y
  have hz : Tendsto z g atTop := Real.tendsto_exp_atTop.comp h.grows
  have hw : Tendsto (z * e) g atTop := hz.atTop_mul_atTop₀ h.rate_grows
  have hc1 := controls_of_remainder hc hz hx
  have hc2 := controls_of_remainder hc hw hd
  have hsmall : (z * e) =o[g] square z := by
    have hh := (isBigO_refl z g).mul_isLittleO h.rate_lt_exp
    exact hh.congr_right fun a => (pow_two _).symm
  refine ⟨grows_of_remainder hz hc hx, ?_,
    ((bound_of_remainder hd).trans_isLittleO hsmall).trans_isBigO (square_bigO hc1.2)⟩
  filter_upwards [hc1.1, hc2.1, h.rate_grows.eventually_ge_atTop 2] with a ha hb he
  calc
    x a / 2 ≤ c * z a := by linarith [ha.2]
    _ ≤ c/2 * (z * e) a := by
      change _ ≤ c/2 * (z a * e a)
      have hp : 0 ≤ c * z a := mul_nonneg hc.le (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left he hp]
    _ ≤ d a := hb.1

/-- The rate of the tower is negligible compared with its value. -/
theorem tower_rate (h : RateBounds g x d) (m : ℕ) :
    (fun a => towerRate m (x a) * d a) =o[g] (fun a => towerValue m (x a)) := by
  induction m with
  | zero =>
    have hi := h.rate_lt_exp.trans (littleO_square (Real.tendsto_exp_atTop.comp h.grows))
    simpa [towerValue,towerRate] using hi.const_mul_left 2
  | succ m ih =>
    let v := fun a => towerValue m (x a)
    have hv : Tendsto v g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp h.grows)
    have h' := (ih.mul_isBigO (isBigO_refl v g)).congr_right (fun a => (pow_two _).symm)
    have hh := h'.trans (sq_exp_littleO hv)
    simp only [towerRate_succ, towerValue_succ]
    exact hh.congr_left fun a => mul_right_comm ..

theorem tower_gap (h : RateBounds g y d) (hx : Tendsto x g atTop)
    (hy : y =o[g] x) (he : e =o[g] x) (hpos : ∀ᶠ a in g, 1 ≤ e a) :
    RateBounds g (square x - y) (fun a => 2 * x a ^ 2 * e a - d a) := by
  have hw := grows_square hx
  have hrem : ((square x - y) - (1 : ℝ) • square x) =o[g] square x := by
    rw [one_smul, sub_sub_cancel_left]
    exact (hy.trans (littleO_square hx)).neg_left
  have hq := controls_of_remainder one_pos hw hrem
  have hd : d =o[g] square x := h.upper.trans_isBigO (square_bigO hy.isBigO)
  refine ⟨grows_of_remainder hw one_pos hrem, ?_, ?_⟩
  · filter_upwards [hq.1, hd.bound one_pos, hpos] with a ha hb he
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs] at hb
    change (x a ^ 2 - y a)/2 ≤ 2 * x a ^ 2 * e a - d a
    change _ ∧ x a ^ 2 - y a ≤ 2 * 1 * x a ^ 2 at ha
    linarith [le_of_abs_le hb, mul_le_mul_of_nonneg_left he (sq_nonneg (x a))]
  · have hh : (fun a => 2 * x a ^ 2 * e a) =o[g] square (square x) := by
      have h1 := (isBigO_refl (square x) g).const_mul_left (2 : ℝ)
      exact (h1.mul_isLittleO (he.trans (littleO_square hx))).congr_right
        fun _ => (pow_two _).symm
    exact (hh.sub (hd.trans (littleO_square hw))).trans_isBigO (square_bigO hq.2)

theorem harmonic (h : RateBounds g z d) (hx : Tendsto x g atTop) (hy : Tendsto y g atTop)
    (hf : ∀ᶠ a in g, 3/4 * z a ≤ Real.log (y a)) :
    RateBounds g (fun a => Flags.harmonic (x a) (y a))
      (fun a => Flags.harmonic (x a) (y a) * capRate (x a) (y a) (d a)) := by
  let G := fun a => Flags.harmonic (x a) (y a)
  have hg : Tendsto G g atTop := harmonic_grows hx hy
  have he : d =o[g] y := by
    have hle : (fun a => Real.exp (3/4 * z a)) ≤ᶠ[g] y :=
      (hf.and (hy.eventually_gt_atTop 0)).mono fun _ h => (Real.le_log_iff_exp_le h.2).mp h.1
    have hb := bigO_of_eventuallyLE
      (Real.tendsto_exp_atTop.comp (h.grows.const_mul_atTop (by norm_num : (0:ℝ)<3/4))) hle
    exact (h.upper.trans ((isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ)<3/4)).comp_tendsto
      h.grows)).trans_isBigO hb
  have hh : ∀ᶠ a in g, 0 < G a ∧ 1 ≤ capRate (x a) (y a) (d a) ∧
      capRate (x a) (y a) (d a) ≤ 1 + G a * (d a / y a) := by
    filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0,
      h.rate_grows.eventually_ge_atTop 1, hg.eventually_gt_atTop 0] with a hp hq hr hs
    refine ⟨hs, (capRate_bounds hp hq hr).1, ?_⟩
    simp only [capRate, G, Flags.harmonic]
    field_simp
    linarith
  refine ⟨hg, ?_, isLittleO_iff.mpr fun c hc => ?_⟩
  · filter_upwards [hh] with a h
    exact (half_le_self h.1.le).trans (le_mul_of_one_le_right h.1.le h.2.1)
  filter_upwards [hh, (littleO_square hg).bound (half_pos hc),
    he.tendsto_div_nhds_zero.eventually (gt_mem_nhds (half_pos hc))] with a hp hq hr
  change ‖G a * capRate (x a) (y a) (d a)‖ ≤ c * ‖G a ^ 2‖
  rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg (sq_nonneg _)] at hq
  rw [Real.norm_of_nonneg (mul_nonneg hp.1.le (zero_le_one.trans hp.2.1)),
    Real.norm_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left hp.2.2 hp.1.le, mul_le_mul_of_nonneg_left hr.le (sq_nonneg (G a))]

end RateBounds
end Hilbert16.Flags
