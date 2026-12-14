module

public import Hilbert16.Flags.VerticalCap

@[expose] public section

/-!
# Angular estimates along the saturated path

We differentiate the path vertically on segments whose width times
the rate of their top logarithm is bounded. The induction controls
each logarithm and each pairwise difference relative to its own rate.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β}

theorem RateBounds.log_bigO {x d : β → ℝ} (h : RateBounds g x d) : x =O[g] d := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h.grows.eventually_ge_atTop 0, h.lower] with a ha hd
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg (by linarith : 0 ≤ d a)]
  linarith

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)

def P (i : Fin (n+1)) : VPath β :=
  fun a v => L.path (R.anchor a) (R.test a) i (point (R.height a) v)

def B (i : Fin (n+1)) : VPath β :=
  fun a v => R.test a i (point (R.height a) v)

def cX (i : Fin (n+1)) : VPath β :=
  fun a v => L.slow i (R.anchor a) * Complex.exp (point (R.height a) v)

def cY (i : Fin (n+1)) : VPath β :=
  fun a v => L.eta i (R.anchor a) * Complex.exp (R.P (L.cap i) a v)

def cT (i : Fin (n+1)) : VPath β :=
  fun a v => Vertical.complexTower (L.depth i-1) (R.P (L.root i) a v)

theorem P_center (i : Fin (n+1)) (a : β) : R.P i a 0 = R.F i a := by
  rw [P, point_zero, L.path_real _ (R.real a)]
  rfl

theorem P_rule (i : Fin (n+1)) (a : β) (v : ℝ) :
    R.P i a v = L.rule (R.anchor a) i (R.B i a v) (point (R.height a) v)
      (fun j => R.P j a v) := L.path_rule ..

theorem P_dep (hi : L.dep i) :
    R.P i = fun a v => (∑ j, (L.coeff i j : ℂ) * Complex.exp (R.P j a v)) + R.B i a v := by
  funext a v
  rw [R.P_rule, rule, ite_eq_left hi]

theorem P_cap (hi : L.capped i) :
    R.P i - R.P (prev i) = Vertical.parallel (R.cX i) (R.cY i) := by
  obtain ⟨hlt, hd, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  funext a v
  simp only [Pi.sub_apply]
  rw [R.P_rule, rule, ite_eq_right hd, ite_eq_right h0, ite_eq_right hp, ite_eq_left hi,
    add_sub_cancel_left]
  rfl

theorem cX_eq (i : Fin (n+1)) : R.cX i = Vertical.capX (R.X i) := by
  funext a v
  simp [cX, X, point, Complex.exp_add, Vertical.capX, Vertical.turning, mul_assoc]

theorem cY_eq (i : Fin (n+1)) :
    R.cY i = Vertical.capY (R.Y i) (R.P (L.cap i)) (R.F (L.cap i)) := by
  funext a v
  simp only [cY, Y, Z, Vertical.capY, Vertical.relative, comp_apply, Complex.ofReal_mul,
    Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, add_sub_cancel]

structure Angular (R : L.Ray g) (w : β → ℝ) (i : Fin (n+1)) : Prop where
  value : Vertical g w (R.P i) (R.F i) (R.D i)
  gaps : ∀ j < i, Vertical g w (R.P i - R.P j) (R.F i - R.F j) (R.D i - R.D j)

structure Controlled (R : L.Ray g) (w : β → ℝ) (i : Fin (n+1)) : Prop where
  diff : ∀ j ≤ i, L.dep j → ∀ᶠ p in slab g w, DifferentiableAt ℝ (R.B j p.1) p.2
  bound : ∀ j ≤ i, L.dep j → slope (R.B j) =O[slab g w] (fun _ => (1:ℝ))

variable {R}

theorem Controlled.mono (h : R.Controlled w i) (he : j ≤ i) : R.Controlled w j :=
  ⟨fun k hk => h.diff k (hk.trans he), fun k hk => h.bound k (hk.trans he)⟩

theorem Angular.of_gap (h : R.Angular w (prev i))
    (hg : Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i)) :
    R.Angular w i := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa only [G, gapD, sub_add_cancel] using hg.add h.value
  · rcases (le_prev hj).eq_or_lt with rfl | hlt
    · exact hg
    · simpa only [G, gapD, sub_add_sub_cancel] using hg.add (h.gaps j hlt)

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem D_bigO (hj : j ≤ i) : R.D j =O[g] R.D i := by
  rcases hj.eq_or_lt with rfl | hj
  · exact isBigO_refl _ _
  exact bigO_of_eventuallyLE (h.D_grows j)
    (((h.D_gap_grows hj).eventually_ge_atTop 0).mono (fun _ he => sub_nonneg.mp he))

theorem gap_bigO (hj : j < i) : (R.D i - R.D j) =O[g] R.D i := by
  exact (isBigO_refl (R.D i) g).sub (h.D_bigO hj.le)

theorem cap_rate_squared (i : Fin (n+1)) : square (R.D (L.cap i)) =o[g] R.Y i := by
  have hr := h.rates (L.cap i)
  have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
    rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
    · rw [← he]
    · exact ((hr.gaps _ he).grows.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hf := hr.logRate.grows
  have hb : (fun a => Real.exp (3/4 * R.F (L.cap i) a)) ≤ᶠ[g] R.Y i :=
    (R.cap_floor he).mono fun a hh => (Real.le_log_iff_exp_le (R.Y_positive i a)).mp hh
  have hb' := bigO_of_eventuallyLE
    (Real.tendsto_exp_atTop.comp (hf.const_mul_atTop (by norm_num : (0:ℝ)<3/4))) hb
  have hh : square (R.D (L.cap i)) =O[g] (fun a => R.F (L.cap i) a ^ 4) :=
    (square_bigO hr.logRate.upper.isBigO).congr_right fun a => (pow_mul _ 2 2).symm
  exact (hh.trans_isLittleO ((isLittleO_pow_exp_pos_mul_atTop 4
    (by norm_num : (0:ℝ)<3/4)).comp_tendsto hf)).trans_isBigO hb'

theorem angular_cap (hi : L.capped i) (hw : Width g w (R.D i)) (hv : R.Angular w (L.cap i)) :
    (∀ᶠ p in slab g w,
      L.denominator (R.anchor p.1) (R.test p.1) i (point (R.height p.1) p.2) ≠ 0) ∧
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  obtain ⟨hlt,hd,hp,_⟩ := L.cap_spec hi
  have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
  have hb := ((h.rates i).gaps _ hpre).log_bigO.trans (h.gap_bigO hpre)
  have hg : Width g w (R.G i) := hw.mono hb
  rw [R.eq_cap hi] at hg
  have hh := hv.value.cap (h.D_grows _) ((R.grows_X hd).eventually_gt_atTop 0)
    (Eventually.of_forall (R.Y_positive i)) (h.cap_rate_squared i) (hw.mono (h.D_bigO hlt.le)) hg
  rw [← R.cX_eq, ← R.cY_eq, ← R.P_cap hi] at hh
  have he := h.eq_cap hi
  rw [R.eq_cap hi] at he ⊢
  exact ⟨hh.1, hh.2.congr .rfl .rfl he.symm⟩

theorem angular_slow (hi : ¬ L.dep i) (hw : Width g w (R.D i)) :
    Vertical g w (R.cX i) (R.X i) (R.X i) :=
  Vertical.slow (hw.zero (h.D_grows i)) (R.far.anchors.mono fun _ h => h.1.slow _ hi)

theorem angular_affine {c : Fin (n+1) → ℝ} {V B : VPath β} {x d : β → ℝ}
    (hc : 0 < c k) (hk : ∀ t, c t ≠ 0 → t ≤ k)
    (hd : (d - c k • R.W k) =o[g] R.W k) (hw : Width g w d)
    (h0 : ∀ᶠ a in g, V a 0 = x a) (hv : ∀ j ≤ k, R.Angular w j)
    (hb : ∀ᶠ p in slab g w, DifferentiableAt ℝ (B p.1) p.2)
    (hs : slope B =O[slab g w] (fun _ => (1:ℝ)))
    (he : V = fun a v => (∑ j, (c j : ℂ) * Complex.exp (R.P j a v)) + B a v) :
    Vertical g w V x d := by
  have hg := (h.rates k).W_grows
  have hd' := (controls_of_remainder hc hg hd).2
  have hdk := (littleO_mul_grows (R.D k) (R.Z_grows k)).trans_isBigO hd'
  refine Vertical.affine (X := R.Z) (D := R.W) (V := fun j a v => Complex.exp (R.P j a v))
    hc hg hd h0 ?_ ?_ hb ?_ he
  · intro j hj
    exact (hv j (hk j hj)).value.exp (hw.small ((h.D_bigO (hk j hj)).trans_isLittleO hdk))
  · intro j hj hne
    exact (h.rates k).W_small (h.rates j) (lt_of_le_of_ne (hk j hj) hne)
  · have hh := hs.trans_isLittleO
      ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (hg.comp (slab_fst (w := w))))
    refine isLittleO_iff.mpr fun c hc => (hh.bound hc).mono fun p hp => ?_
    simpa [base] using hp

theorem angular_dependent (hi : L.dep i) (hw : Width g w (R.D i))
    (hb : R.Controlled w i) (hv : ∀ j < i, R.Angular w j) :
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    let c := fun t => L.coeff i t - L.coeff (prev i) t
    have htop : ∀ t, c t ≠ 0 → t ≤ k :=
      fun t ht => le_of_not_gt (fun h => ht (sub_eq_zero.mpr (he _ h).symm))
    have hd := h.dep_difference hi hj he (fun t _ => h.rates t)
    have hi' := hb.diff _ le_rfl hi
    have hj' := hb.diff _ hp.le hj
    refine h.angular_affine (B := R.B i - R.B (prev i)) (c := c) (sub_pos.mpr hc) htop hd
      (hw.mono (h.gap_bigO hp)) ?_ (fun t ht => hv _ (ht.trans_lt hk))
      ((hi'.and hj').mono fun _ h => h.1.sub h.2) ?_ ?_
    · exact Eventually.of_forall fun a => by simp [G, R.P_center]
    · refine ((hb.bound _ le_rfl hi).sub (hb.bound _ hp.le hj)).congr' ?_ .rfl
      filter_upwards [hi', hj'] with p hf hg
      exact (deriv_sub hf hg).symm
    · funext a v
      simp only [Pi.sub_apply, c, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      rw [congrFun (congrFun (R.P_dep hi) a) v, congrFun (congrFun (R.P_dep hj) a) v]
      abel
  have hd := h.dep_remainder hi (fun j _ => h.rates j)
  have hh := h.angular_affine (L.coeff_pos hi) (fun _ => L.coeff_le_child) hd hw
    (Eventually.of_forall (R.P_center i)) (fun t ht => hv t (ht.trans_lt (L.child_lt hi)))
    (hb.diff _ le_rfl hi) (hb.bound _ le_rfl hi) (R.P_dep hi)
  have hs := h.below_last_dependent hi hj (h.rates _)
  exact hh.sub_lower_order (hv _ hp).value (h.D_grows i)
    (hs.trans_isBigO (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows hd).2)

theorem angular_tower (hi : ¬ L.dep i) (h0 : i ≠ 0) (hp : L.dep (prev i))
    (hw : Width g w (R.D i)) (hv : ∀ j < i, R.Angular w j) :
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  let p := prev i
  let k := L.root p
  have hk : k < i := (L.root_le p).trans_lt (prev_lt h0)
  have ht : Tendsto (R.T p) g atTop := headTower_grows _ (R.Z_grows _)
  let d := R.T p * R.towerD p
  have hd : ∀ᶠ a in g, 1 ≤ R.towerD p a := by
    filter_upwards [(R.grows k).1.eventually_ge_atTop 0, (h.D_grows k).eventually_ge_atTop 1]
      with a ha hb
    exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans (towerRate_two_le _ ha)) hb
  have he : (fun a => 2 * R.T p a * d a) + R.X i =ᶠ[g] R.D i := by
    filter_upwards [h.eq_rule i] with a ha
    simp only [ha, rateRule, hi, h0, hp, ↓reduceIte, Pi.add_apply, d, Pi.mul_apply, p]
    ring
  have hs : (R.T p * d) =O[g] R.D i := by
    refine IsBigO.of_bound' ?_
    filter_upwards [ht.eventually_ge_atTop 0, hd, he, (R.grows_X hi).eventually_ge_atTop 0]
      with a ht hd he hx
    have hd' : 0 ≤ d a := mul_nonneg ht (zero_le_one.trans hd)
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg ht hd'), ← he, Pi.add_apply,
      Real.norm_of_nonneg (by positivity)]
    nlinarith only [mul_nonneg ht hd', hx]
  have hsm := hw.small ((littleO_mul_grows d ht).trans_isBigO hs)
  have hz : Vertical g w (R.cT p) (R.T p) d :=
    (hv k hk).value.tower (R.grows k).1 (L.depth p-1) (width_of_small hsm)
  have hu := (hz.squared ht hsm).add (h.angular_slow hi hw)
  have hr : Vertical g w (R.P i) (R.F i) (R.D i) := by
    refine hu.congr (Eventually.of_forall fun a => funext fun v => ?_)
      (EventuallyEq.of_eq (R.eq_tower hi h0 hp).symm) he
    rw [R.P_rule, rule, ite_eq_right hi, ite_eq_right h0, ite_eq_left hp]
    rfl
  have hc := L.chain p
  have hlt : R.F p =o[g] R.T p := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hp)
  have hh : square (R.T p) =O[g] (R.T p * d) := by
    refine bigO_of_eventuallyLE (grows_square ht) ?_
    filter_upwards [hd] with a ha
    simp only [square, d, Pi.mul_apply, ← mul_assoc, ← pow_two]
    exact le_mul_of_one_le_right (sq_nonneg _) ha
  exact hr.sub_lower_order (hv p (prev_lt h0)).value (h.D_grows i)
    ((h.rates p).logRate.upper.trans_isBigO ((square_bigO hlt.isBigO).trans (hh.trans hs)))

/-- First-order estimates of Proposition 4.18, including controlled determinations. -/
theorem angular (i : Fin (n+1)) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.Angular w i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : ∀ j < i, R.Angular w j :=
      fun j hj => ih j hj (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
    by_cases h0 : i = 0
    · subst i
      refine ⟨?_, fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      refine (h.angular_slow L.zero_free hw).congr ?_ (EventuallyEq.of_eq R.eq_zero.symm) ?_
      · refine Eventually.of_forall fun a => funext fun v => ?_
        rw [R.P_rule, rule, ite_eq_right L.zero_free, ite_eq_left rfl]
        rfl
      · filter_upwards [h.eq_rule 0] with a ha
        simp [ha, rateRule, L.zero_free]
    refine (hv _ (prev_lt h0)).of_gap ?_
    by_cases hi : L.dep i
    · exact h.angular_dependent hi hw hb hv
    by_cases hp : L.dep (prev i)
    · exact h.angular_tower hi h0 hp hw hv
    by_cases hc : L.capped i
    · exact (h.angular_cap hc hw (hv _ (L.cap_spec hc).1)).2
    refine (h.angular_slow hi hw).congr ?_ (EventuallyEq.of_eq (R.eq_slow hi h0 hp hc).symm) ?_
    · refine Eventually.of_forall fun a => funext fun v => ?_
      simp only [Pi.sub_apply]
      rw [R.P_rule, rule, ite_eq_right hi, ite_eq_right h0, ite_eq_right hp, ite_eq_right hc,
        add_sub_cancel_left]
      rfl
    · filter_upwards [h.eq_rule i] with a ha
      simp [gapD, ha, rateRule, hi, h0, hp, hc]

theorem no_poles (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, ∀ j ≤ i, L.capped j →
      L.denominator (R.anchor p.1) (R.test p.1) j (point (R.height p.1) p.2) ≠ 0 := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i ∧ L.capped j
  · have hk := (L.cap_spec hj.2).1.le.trans hj.1
    have hv := h.angular _ (hw.mono (h.D_bigO hk)) (hb.mono hk)
    exact (h.angular_cap hj.2 (hw.mono (h.D_bigO hj.1)) hv).1.mono fun _ he _ _ => he
  exact Eventually.of_forall fun _ he hc => (hj ⟨he,hc⟩).elim

theorem analytic_slab (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ha : ∀ᶠ p in slab g w, ∀ j ≤ i, L.dep j →
      AnalyticAt ℂ (R.test p.1 j) (point (R.height p.1) p.2)) :
    ∀ᶠ p in slab g w, ∀ j ≤ i,
      AnalyticAt ℂ (L.path (R.anchor p.1) (R.test p.1) j) (point (R.height p.1) p.2) := by
  filter_upwards [ha, h.no_poles hw hb] with p ha hc
  exact L.path_analytic ha hc

theorem width (C : ℝ) (i : Fin (n+1)) : Width g (fun a => C / R.D i a) (R.D i) := by
  refine IsBigO.of_bound ‖C‖ ?_
  filter_upwards [(h.D_grows i).eventually_gt_atTop 0] with a ha
  simp [ha.ne']

end Smooth
end Layout.Ray
end Hilbert16.Flags
