module

public import Hilbert16.Flags.VerticalRules

@[expose] public section

/-!
# Vertical control through a harmonic cap

The relative change in the ratio of the two summands need not be small.
Multiplying it by the weight of the slow summand in the denominator, or
by its weight in the differentiated numerator, gives a vanishing error.
This proves pole avoidance and relative control even through the transition.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Vertical

variable {β : Type*} {g : Filter β} {w z d x y : β → ℝ} {F : VPath β}

theorem exp_difference_bigO {f : β → ℂ} (h : f =O[g] fun _ => (1:ℝ)) :
    (fun a => Complex.exp (f a) - 1) =O[g] f := by
  obtain ⟨C,hC⟩ := h.bound
  refine IsBigO.of_bound (Real.exp C) ?_
  filter_upwards [hC] with a ha
  simp only [norm_one, mul_one] at ha
  have hh : ‖Complex.exp (f a) - 1‖ ≤ ‖f a‖ * Real.exp ‖f a‖ := by
    simpa using norm_exp_sub_sum_le_norm_mul_exp (f a) 1
  exact hh.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha)
    (norm_nonneg _)).trans_eq (mul_comm ..))

theorem displacement_bigO (h : Vertical g w F z d) :
    (sample F - base z) =O[slab g w] offset d := by
  have he := h.displacement.isBigO.add ((isBigO_refl (offset d) (slab g w)).const_smul_left I)
  exact he.congr_left fun _ => sub_add_cancel ..

def turning (v : ℝ) : ℂ := Complex.exp (point 0 v)

def relative (F : VPath β) (z : β → ℝ) (a : β) (v : ℝ) : ℂ :=
  Complex.exp (F a v - (z a : ℂ))

def deviation (F : VPath β) (z : β → ℝ) (p : β × ℝ) : ℂ :=
  turning p.2 / sample (relative F z) p - 1

theorem deviation_bigO (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hw : Width g w d) : deviation F z =O[slab g w] offset d := by
  have h1 : (fun p : β × ℝ => point 0 p.2) =O[slab g w] offset d := by
    refine IsBigO.of_bound' ?_
    filter_upwards [slab_fst.eventually (hd.eventually_ge_atTop 1)] with p hp
    simp only [point, ofReal_zero, zero_add, offset, base, norm_mul, norm_I, norm_real, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (hp.trans (le_abs_self _))
  have ht := h1.sub h.displacement_bigO
  have hb := (ht.trans (offset_bound d)).trans (hw.comp_tendsto slab_fst)
  refine ((exp_difference_bigO hb).trans ht).congr_left ?_
  intro p
  exact congrArg (· - 1) (Complex.exp_sub ..)

theorem weighted_deviation {e : β → ℝ} (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hw : Width g w d) (he : Tendsto (w * (e*d)) g (𝓝 0)) :
    Tendsto (base e * deviation F z) (slab g w) (𝓝 0) := by
  have ht := (isBigO_refl (base e) (slab g w)).mul (h.deviation_bigO hd hw)
  have h' : (base e * deviation F z) =O[slab g w] offset (e*d) := by
    refine ht.congr_right ?_
    intro p
    simp only [offset, base, Pi.mul_apply, ofReal_mul]
    ring
  exact (h'.trans (offset_bound (e*d))).trans_tendsto (he.comp slab_fst)

private def weight (x y : ℝ) := x / (y + x)

private theorem weight_bounds {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 1 ≤ d) :
    0 ≤ weight x y ∧ weight x y ≤ weight (x*d) y ∧
      weight (x*d) y ≤ 1 ∧ weight (x*d) y*d ≤ harmonic x y * (d^2 / y) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hh : x ≤ x*d := le_mul_of_one_le_right hx.le hd
  unfold weight
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hh hy.le]
  calc
    _ ≤ x*d / (y+x) * d := by gcongr
    _ = _ := by unfold harmonic; field_simp; ring

private theorem weight_small {e : β → ℝ} (hx : ∀ᶠ a in g, 0 < x a)
    (hy : ∀ᶠ a in g, 0 < y a) (hd : Tendsto d g atTop) (hs : square d =o[g] y)
    (he : ∀ᶠ a in g, 0 ≤ e a ∧ e a ≤ weight (x a*d a) (y a)) :
    (e*d) =o[g] (fun a => harmonic (x a) (y a)) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [hx, hy, hd.eventually_ge_atTop 1, he, hs.bound hc] with a hx hy hd he hs
  have hd0 : 0 < d a := zero_lt_one.trans_le hd
  have hg : 0 ≤ harmonic (x a) (y a) := by unfold harmonic; positivity
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg he.1 hd0.le), Real.norm_of_nonneg hg]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hy.le] at hs
  exact ((mul_le_mul_of_nonneg_right he.2 hd0.le).trans (weight_bounds hx hy hd).2.2.2).trans
    ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mpr hs) hg).trans_eq (mul_comm ..))

def capX (x : β → ℝ) (a : β) (v : ℝ) := (x a : ℂ) * turning v

def capY (y : β → ℝ) (F : VPath β) (z : β → ℝ) (a : β) (v : ℝ) :=
  (y a : ℂ) * relative F z a v

def parallel (A B : VPath β) (a : β) (v : ℝ) := A a v * B a v / (A a v + B a v)

theorem parallel_deriv {f k : ℝ → ℂ} {v : ℝ} {H : ℂ}
    (hf : HasDerivAt f (f v * I) v) (hk : HasDerivAt k (k v * H) v)
    (hn : f v + k v ≠ 0) :
    HasDerivAt (fun t => f t * k t / (f t + k t))
      (f v * k v * (I * k v + f v * H) / (f v + k v)^2) v := by
  have hh := (hf.fun_mul hk).fun_div (hf.fun_add hk) hn
  convert hh using 1
  ring

private theorem denom_eq (X Y A B : ℂ) (hs : Y + X ≠ 0) (hb : B ≠ 0) :
    X*A+Y*B = (Y+X)*B*(1 + X/(Y+X)*(A/B-1)) := by
  field_simp; ring

private theorem cap_algebra (X Y D A B H : ℂ) (hx : X ≠ 0) (hy : Y ≠ 0) (hd : D ≠ 0)
    (hs : Y+X ≠ 0) (ht : Y+X*D ≠ 0) (hb : B ≠ 0)
    (he : 1 + X/(Y+X)*(A/B-1) ≠ 0) :
    A / (1 + X/(Y+X)*(A/B-1))^2 *
      (I + X*D/(Y+X*D)*(H/D-I) + X*D/(Y+X*D)*(A/B-1)*(H/D)) =
      (X*A * (Y*B) * (I*(Y*B)+X*A*H) / (X*A+Y*B)^2) /
        (X*Y/(X+Y) * ((Y+X*D)/(X+Y))) := by
  have hn : I + X*D/(Y+X*D)*(H/D-I) + X*D/(Y+X*D)*(A/B-1)*(H/D) =
      (I*(Y*B)+X*A*H)/((Y+X*D)*B) := by field_simp; ring
  rw [hn, denom_eq _ _ _ _ hs hb, add_comm X Y]
  generalize 1 + X/(Y+X)*(A/B-1) = S at he ⊢
  field_simp

theorem cap (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hx : ∀ᶠ a in g, 0 < x a) (hy : ∀ᶠ a in g, 0 < y a) (hs : square d =o[g] y)
    (hw : Width g w d) (hg : Width g w (fun a => harmonic (x a) (y a))) :
    (∀ᶠ p in slab g w, sample (capX x) p + sample (capY y F z) p ≠ 0) ∧
      Vertical g w (parallel (capX x) (capY y F z)) (fun a => harmonic (x a) (y a))
        (fun a => harmonic (x a) (y a) * capRate (x a) (y a) (d a)) := by
  let e := fun a => weight (x a) (y a)
  let r := fun a => weight (x a*d a) (y a)
  let Δ := deviation F z
  let S := fun p => 1 + base e p * Δ p
  let H := fun p => slope F p / base d p
  let N := fun p => I + base r p * (H p - I) + base r p * Δ p * H p
  have he : ∀ᶠ a in g, 0 ≤ e a ∧ e a ≤ r a ∧ r a ≤ 1 := by
    filter_upwards [hx, hy, hd.eventually_ge_atTop 1] with a hx hy hd
    obtain ⟨h1,h2,h3,_⟩ := weight_bounds hx hy hd
    exact ⟨h1,h2,h3⟩
  have hs' : Tendsto S (slab g w) (𝓝 1) := by
    have hh := weight_small hx hy hd hs (he.mono fun _ h => ⟨h.1,h.2.1⟩)
    have hv := (h.weighted_deviation hd hw (hg.small hh)).const_add 1
    rw [add_zero] at hv
    exact hv
  have hn : Tendsto N (slab g w) (𝓝 I) := by
    have hh := weight_small hx hy hd hs (he.mono fun _ h => ⟨h.1.trans h.2.1,le_rfl⟩)
    have hv := h.weighted_deviation hd hw (hg.small hh)
    have hr : (fun p => base r p * (H p - I)) =O[slab g w] (fun p => H p - I) := by
      refine IsBigO.of_bound' ?_
      filter_upwards [slab_fst.eventually he] with p hp
      rw [norm_mul, base, norm_real, Real.norm_of_nonneg (hp.1.trans hp.2.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) hp.2.2
    have hz := h.normalized.sub_const I
    rw [sub_self] at hz
    have ht := ((hr.trans_tendsto hz).const_add I).add (hv.mul h.normalized)
    rw [zero_mul, add_zero, add_zero] at ht
    exact ht
  have hs0 := hs'.eventually_ne one_ne_zero
  let A := capX x
  let B := capY y F z
  have hden : ∀ᶠ p in slab g w, sample A p + sample B p ≠ 0 := by
    filter_upwards [slab_fst.eventually hx, slab_fst.eventually hy, hs0] with p hx hy he
    have hh : (y p.1 : ℂ) + (x p.1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy hx).ne'
    have hb : relative F z p.1 p.2 ≠ 0 := Complex.exp_ne_zero _
    simp only [S, base, e, weight, ofReal_div, ofReal_add, Δ, deviation, sample] at he
    unfold sample A B capX capY
    rw [denom_eq _ _ _ _ hh hb]
    exact mul_ne_zero (mul_ne_zero hh hb) he
  have hdiff : ∀ᶠ p in slab g w, HasDerivAt (parallel A B p.1)
      (sample A p * sample B p * (I * sample B p + sample A p * slope F p) /
        (sample A p + sample B p)^2) p.2 := by
    filter_upwards [h.diff, hden] with p hf hn
    have ha := ((point_deriv 0 p.2).cexp).const_mul (x p.1 : ℂ)
    have hb := ((hf.hasDerivAt.sub_const (z p.1 : ℂ)).cexp).const_mul (y p.1 : ℂ)
    rw [← mul_assoc] at ha hb
    exact parallel_deriv ha hb hn
  refine ⟨hden, of_normalized ?_ (hdiff.mono fun _ h => h.differentiableAt) ?_ ?_⟩
  · filter_upwards [h.center] with a ha
    simp [parallel, capX, capY, harmonic, turning, relative, ha]
  · filter_upwards [hx, hy, h.pos] with a hx hy hd
    unfold harmonic capRate
    positivity
  have ha : Tendsto (fun p : β × ℝ => turning p.2) (slab g w) (𝓝 1) := by
    have hh := (phase (fun _ : β => (0 : ℝ))).exp_ratio
      ((hw.zero hd).congr (fun _ => (mul_one _).symm))
    simpa only [turning, sample, Real.exp_zero, ofReal_one, div_one] using hh
  have ht := (ha.div (hs'.pow 2) (pow_ne_zero _ one_ne_zero)).mul hn
  rw [one_pow, div_one, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hdiff, hs0, slab_fst.eventually hx, slab_fst.eventually hy,
    slab_fst.eventually h.pos] with p hp he hx hy hd
  have hh : (y p.1 : ℂ) + (x p.1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy hx).ne'
  have hh' : (y p.1 : ℂ) + (x p.1 : ℂ) * (d p.1 : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos hy (mul_pos hx hd)).ne'
  have hv : slope (parallel A B) p = _ := hp.deriv
  rw [hv]
  simp only [S, N, H, base, e, r, weight, harmonic, capRate, ofReal_div, ofReal_mul,
    ofReal_add, Δ, deviation, sample, A, B, capX, capY, Pi.div_apply] at he ⊢
  exact cap_algebra _ _ _ _ _ _ (ofReal_ne_zero.mpr hx.ne') (ofReal_ne_zero.mpr hy.ne')
    (ofReal_ne_zero.mpr hd.ne') hh hh' (Complex.exp_ne_zero _) he

end Hilbert16.Flags.Vertical
