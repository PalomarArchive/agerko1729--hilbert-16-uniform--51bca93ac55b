module

public import Hilbert16.Flags.Journey.Approach

@[expose] public section

/-!
# Growth comparisons on the real ray

Uniformity is expressed using an arbitrary filter on test points.
In particular the test parameter can include both an anchor and
an arbitrary real point of its forward ray.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {x y : β → ℝ}

theorem grows_of_remainder {c : ℝ} (hy : Tendsto y g atTop) (hc : 0 < c)
    (hr : (x - c • y) =o[g] y) : Tendsto x g atTop := by
  refine tendsto_atTop_mono' g ?_ (hy.const_mul_atTop (half_pos hc))
  filter_upwards [hy.eventually_gt_atTop 0, hr.bound (half_pos hc)] with a ha hb
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha] at hb
  linarith [(neg_le_of_abs_le hb)]

theorem bound_of_remainder {c : ℝ} (hr : (x - c • y) =o[g] y) : x =O[g] y := by
  simpa only [Pi.sub_apply, sub_add_cancel] using hr.isBigO.add ((isBigO_refl y g).const_smul_left c)

theorem grows_sub_of_littleO (hx : Tendsto x g atTop) (h : y =o[g] x) :
    Tendsto (x - y) g atTop := by
  refine grows_of_remainder hx one_pos ?_
  rw [one_smul, sub_sub_cancel_left]
  exact h.neg_left

theorem exp_littleO (h : Tendsto (x - y) g atTop) :
    (Real.exp ∘ y) =o[g] (Real.exp ∘ x) := by
  refine isLittleO_of_tendsto (fun _ h => (Real.exp_ne_zero _ h).elim) ?_
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  simpa only [comp_def, Pi.sub_apply, neg_sub, Real.exp_sub] using he

theorem littleO_square (hx : Tendsto x g atTop) : x =o[g] (fun a => x a ^ 2) := by
  have h := ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hx).mul_isBigO (isBigO_refl x g)
  simpa [pow_two] using h

theorem dominant_sum {ι : Type*} [Fintype ι] {z : ι → β → ℝ} {c : ι → ℝ}
    {b : β → ℝ} {k : ι} (hb : b =o[g] z k)
    (hs : ∀ j, j ≠ k → c j ≠ 0 → z j =o[g] z k) :
    ((∑ j, c j • z j) + b - c k • z k) =o[g] z k := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_right_comm, add_sub_cancel_right]
  have hsum : (∑ j ∈ Finset.univ.erase k, c j • z j) =o[g] z k := by
    refine IsLittleO.sum fun j hj => ?_
    by_cases h : c j = 0
    · rw [h, zero_smul]; exact isLittleO_zero _ _
    · exact (hs j (Finset.mem_erase.mp hj).1 h).const_smul_left _
  exact hsum.add hb

def harmonic (x y : ℝ) : ℝ := x*y/(x+y)

theorem harmonic_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y / 2 ≤ harmonic x y ∧ harmonic x y ≤ min x y := by
  unfold harmonic
  rw [le_div_iff₀ (add_pos hx hy), le_min_iff, div_le_iff₀ (add_pos hx hy),
    div_le_iff₀ (add_pos hx hy)]
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left x y) hy.le,
    mul_le_mul_of_nonneg_right (min_le_right x y) hx.le]

theorem harmonic_grows (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) :
    Tendsto (fun a => harmonic (x a) (y a)) g atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0,
    hx.eventually_ge_atTop (2*M), hy.eventually_ge_atTop (2*M)] with a hp hq ha hb
  linarith [(harmonic_bounds hp hq).1, le_min ha hb]

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j k : Fin (n+1)}

def headTower (k : ℕ) (z : β → ℝ) : β → ℝ := fun a => Real.exp^[k] (z a ^ 2)

theorem headTower_grows (k : ℕ) (hx : Tendsto x g atTop) :
    Tendsto (headTower k x) g atTop := grows_iterate_exp (grows_square hx) k

theorem Chain.lt_tower {m : ℕ} {F : Fin (n+1) → β → ℝ} (hc : L.Chain i j m)
    (hg : ∀ k ≤ i, Tendsto (F k) g atTop)
    (ho : ∀ k ≤ i, L.dep k → F k =O[g] (Real.exp ∘ F (L.child k))) (hm : 0 < m) :
    F i =o[g] headTower (m-1) (Real.exp ∘ F j) := by
  induction hc with
  | free h => contradiction
  | @step i j m hi hc ih =>
    rw [Nat.add_sub_cancel]
    have hj := (hc.endpoints.2.1.trans (L.child_lt hi).le)
    have he := Real.tendsto_exp_atTop.comp (hg _ hj)
    cases m with
    | zero =>
      cases hc
      exact (ho _ le_rfl hi).trans_isLittleO (littleO_square he)
    | succ m =>
      have hlt := ih (fun k hk => hg k (hk.trans (L.child_lt hi).le))
        (fun k hk => ho k (hk.trans (L.child_lt hi).le)) (Nat.succ_pos m)
      have hh := exp_littleO (grows_sub_of_littleO (headTower_grows m he) hlt)
      have het : headTower (m+1) (Real.exp ∘ F j) = Real.exp ∘ headTower m (Real.exp ∘ F j) :=
        funext fun _ => iterate_succ_apply' _ _ _
      rw [het]
      exact (ho _ le_rfl hi).trans_isLittleO hh

/-- The path samples. The filter on samples can be strictly finer
than the filter obtained from the anchors alone. -/
structure Ray (L : Layout f l n) (g : Filter β) where
  anchor : β → α
  height : β → ℝ
  far : L.Approach g anchor height
  backstep : ℝ
  lower : ∀ᶠ a in g, -backstep ≤ height a
  test : β → Fin (n+1) → ℂ → ℂ
  real : ∀ a i, L.dep i → (test a i (height a)).im = 0
  bounded : ∀ i, L.dep i → (fun a => (test a i (height a)).re) =O[g] (fun _ => (1 : ℝ))

namespace Ray

variable (R : L.Ray g)

def F (i : Fin (n+1)) (a : β) := L.realPath (R.anchor a) (R.test a) i (R.height a)
abbrev Z (i : Fin (n+1)) := Real.exp ∘ R.F i
def bg (i : Fin (n+1)) (a : β) := (R.test a i (R.height a)).re
def X (i : Fin (n+1)) (a : β) := L.slow i (R.anchor a) * Real.exp (R.height a)
def Y (i : Fin (n+1)) (a : β) := L.eta i (R.anchor a) * R.Z (L.cap i) a
def G (i : Fin (n+1)) := R.F i - R.F (prev i)
def T (i : Fin (n+1)) := headTower (L.depth i-1) (R.Z (L.root i))

theorem eq_rule (i : Fin (n+1)) (a : β) :
    R.F i a = L.realRule (R.anchor a) i (R.bg i a) (R.height a) (fun j => R.F j a) :=
  L.realPath_rule _ (R.real a) _

theorem eq_dep (hi : L.dep i) : R.F i = (∑ j, L.coeff i j • R.Z j) + R.bg i := by
  ext a
  rw [R.eq_rule]
  simp [realRule, hi, Finset.sum_apply, Z]

theorem eq_zero : R.F 0 = R.X 0 := by
  ext a
  rw [R.eq_rule]
  simp [realRule, L.zero_free, X]

theorem eq_tower (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i)) :
    R.F i = (fun a => R.T (prev i) a ^ 2) + R.X i := by
  ext a
  rw [R.eq_rule]
  simp [realRule, hi, h0, hd, X, T, Z, headTower]

theorem eq_cap (hi : L.capped i) : R.G i = fun a => harmonic (R.X i a) (R.Y i a) := by
  obtain ⟨hle, hfree, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hle).ne'
  ext a
  change R.F i a - _ = _
  rw [R.eq_rule]
  simp [realRule, hi, h0, hp, hfree, harmonic, X, Y, Z]

theorem eq_slow (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : ¬ L.dep (prev i)) (hc : ¬ L.capped i) :
    R.G i = R.X i := by
  ext a
  change R.F i a - _ = _
  rw [R.eq_rule]
  simp [realRule, hi, h0, hd, hc, X]

private theorem grows_X_fixed (hi : ¬ L.dep i) {b : α} (hb : L.FixedAnchor b)
    (he : R.anchor =ᶠ[g] (fun _ => b)) (hu : Tendsto R.height g atTop) :
    Tendsto (R.X i) g atTop := by
  refine ((Real.tendsto_exp_atTop.comp hu).const_mul_atTop (hb.1.slow i hi)).congr' ?_
  filter_upwards [he] with a ha
  rw [X,ha]
  rfl

theorem grows_X [l.NeBot] (hi : ¬ L.dep i) : Tendsto (R.X i) g atTop := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap; exact R.grows_X_fixed hi hb he hu
  have h := (L.slow_grows hi).comp hf
  refine tendsto_atTop_mono' g ?_ (h.atTop_mul_const (Real.exp_pos (-R.backstep)))
  filter_upwards [R.lower, h.eventually_gt_atTop 0] with a ha h'
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) h'.le

theorem Y_positive (i : Fin (n+1)) (a : β) : 0 < R.Y i a :=
  mul_pos (L.eta_pos _ _) (Real.exp_pos _)

/-- The anchor floor works on every fixed backstep. -/
theorem cap_floor (h : R.F 0 ≤ᶠ[g] R.F (L.cap i)) :
    ∀ᶠ a in g, 3/4 * R.F (L.cap i) a ≤ Real.log (R.Y i a) := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap
  · have h₀ := (R.eq_zero.symm ▸ R.grows_X_fixed L.zero_free hb he hu : Tendsto (R.F 0) g atTop)
    filter_upwards [h₀.eventually_ge_atTop (-4*Real.log (L.eta i b)),h,he] with x hx hv he
    change _ ≤ Real.log (L.eta i (R.anchor x) * Real.exp (R.F (L.cap i) x))
    rw [he,Real.log_mul (L.eta_pos _ _).ne' (Real.exp_ne_zero _),Real.log_exp]
    linarith
  let c := Real.exp (-R.backstep)
  have hc : 0 < c := Real.exp_pos _
  let W := L.anchorLog 0 ∘ R.anchor
  have hw : Tendsto W g atTop := (L.grows_anchorLog 0).comp hf
  have hroot := (Real.tendsto_sqrt_atTop.comp hw).eventually_ge_atTop (4/c)
  rw [R.eq_zero] at h
  filter_upwards [hw.eventually_ge_atTop 0, hroot, R.lower, h] with a ha hr hb hle
  have hx : W a * c ≤ R.F (L.cap i) a :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) ha).trans hle
  have hsq : 4 * Real.sqrt (W a) ≤ W a * c := by
    calc
      _ ≤ (Real.sqrt (W a) * c) * Real.sqrt (W a) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hr) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt ha]
  have he : -Real.sqrt (W a) ≤ Real.log (L.eta i (R.anchor a)) :=
    (Real.le_log_iff_exp_le (L.eta_pos _ _)).mpr (le_max_right ..)
  change _ ≤ Real.log (L.eta i (R.anchor a) * Real.exp (R.F (L.cap i) a))
  rw [Real.log_mul (L.eta_pos _ _).ne' (Real.exp_ne_zero _), Real.log_exp]
  linarith

theorem grows_Y (h : R.F 0 ≤ᶠ[g] R.F (L.cap i)) (hk : Tendsto (R.F (L.cap i)) g atTop) :
    Tendsto (R.Y i) g atTop := by
  have h' := tendsto_atTop_mono' g (R.cap_floor h) (hk.const_mul_atTop (by norm_num : (0:ℝ)<3/4))
  exact (Real.tendsto_exp_atTop.comp h').congr' (Eventually.of_forall fun _ =>
    Real.exp_log (R.Y_positive _ _))

private theorem cap_gap_at [l.NeBot] (hi : L.capped i)
    (hh : R.F 0 ≤ᶠ[g] R.F (L.cap i)) : R.G i =o[g] R.Z (L.cap i) := by
  rcases R.far with hf | ⟨b,hb,he,hu⟩
  swap
  · have h₀ : Tendsto (R.F 0) g atTop := R.eq_zero.symm ▸ R.grows_X L.zero_free
    have hz : R.F 0 =o[g] R.Z 0 := (log_littleO (Real.tendsto_exp_atTop.comp h₀)).congr_left (fun _ => Real.log_exp _)
    have ht : R.Z 0 =O[g] R.Z (L.cap i) := IsBigO.of_bound' (hh.mono fun x hx => by
      simpa only [Z,comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp] using hx)
    refine IsBigO.trans_isLittleO ?_ (hz.trans_isBigO ht)
    rw [R.eq_cap hi,R.eq_zero]
    refine IsBigO.of_bound (L.slow i b) ?_
    filter_upwards [he] with x he
    have hi' : 0 < R.X i x := by rw [X,he]; exact mul_pos (hb.1.slow _ (L.cap_spec hi).2.1) (Real.exp_pos _)
    have hy := R.Y_positive i x
    rw [Real.norm_of_nonneg (show 0 ≤ harmonic _ _ from (div_pos (mul_pos hi' hy) (add_pos hi' hy)).le)]
    refine ((harmonic_bounds hi' hy).2.trans (min_le_left ..)).trans ?_
    have hr : Real.exp (R.height x) ≤ R.X 0 x := by
      rw [X,he,slow,ite_eq_left rfl]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hb.2
    rw [X,he]
    exact mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) (hb.1.slow _ (L.cap_spec hi).2.1).le
  have hη := (L.eta_tends_zero hi).comp hf
  have hx := R.grows_X (L.cap_spec hi).2.1
  refine isLittleO_iff.mpr fun c hc => ?_
  rw [R.eq_cap hi]
  filter_upwards [hx.eventually_gt_atTop 0, hη.eventually (gt_mem_nhds hc)] with a ha he
  have hy := R.Y_positive i a
  have hz : 0 < R.Z (L.cap i) a := Real.exp_pos _
  have hg : 0 ≤ harmonic (R.X i a) (R.Y i a) := (div_pos (mul_pos ha hy) (add_pos ha hy)).le
  rw [Real.norm_of_nonneg hg, Real.norm_of_nonneg hz.le]
  exact ((harmonic_bounds ha hy).2.trans (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_right he.le hz.le)

/-- The free logarithm immediately below the lowest dependent index
is negligible relative to the leading child of that index. -/
private theorem below_last_at [l.NeBot] (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hf : R.F 0 ≤ᶠ[g] R.F (L.child i))
    (hg : Tendsto (R.F (L.child i)) g atTop) :
    R.F (prev i) =o[g] R.Z (L.child i) := by
  have hci := L.child_lt hi
  have h : ∀ j, L.child i ≤ j → j < i → R.F j =o[g] R.Z (L.child i) := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hle hj
      rcases hle.eq_or_lt with rfl | hlt
      · exact (log_littleO (Real.tendsto_exp_atTop.comp hg)).congr_left fun _ => Real.log_exp _
      · have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
        have hcap := (L.caps_range hi hp).2 j hlt hj
        have hgap := R.cap_gap_at ⟨i, hcap⟩ (by rwa [L.cap_eq hcap])
        rw [L.cap_eq hcap] at hgap
        have h' := hgap.add (ih _ hpre (le_prev hlt) (hpre.trans hj))
        simpa only [G, Pi.sub_apply, sub_add_cancel] using h'
  exact h _ (le_prev hci) (prev_lt ((Fin.zero_le _).trans_lt hci).ne')

theorem dep_remainder (hi : L.dep i)
    (hg : Tendsto (R.F (L.child i)) g atTop)
    (hgap : ∀ j < L.child i, Tendsto (R.F (L.child i) - R.F j) g atTop) :
    (R.F i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
  rw [R.eq_dep hi]
  refine dominant_sum (littleO_of_bounded (R.bounded i hi) (Real.tendsto_exp_atTop.comp hg)) ?_
  exact fun j hj he => exp_littleO (hgap j (lt_of_le_of_ne (L.coeff_le_child he) hj))

theorem dep_difference (hi : L.dep i) (hj : L.dep j)
    (hk : ∀ h > k, L.coeff j h = L.coeff i h)
    (hg : Tendsto (R.F k) g atTop) (hgap : ∀ y < k, Tendsto (R.F k - R.F y) g atTop) :
    (R.F i - R.F j - (L.coeff i k - L.coeff j k) • R.Z k) =o[g] R.Z k := by
  let c := fun u => L.coeff i u - L.coeff j u
  have he : R.F i - R.F j = (∑ u, c u • R.Z u) + (R.bg i - R.bg j) := by
    simp only [R.eq_dep hi, R.eq_dep hj, c, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine dominant_sum (littleO_of_bounded ((R.bounded _ hi).sub (R.bounded _ hj))
    (Real.tendsto_exp_atTop.comp hg)) ?_
  intro h hne hc
  have hlt := (lt_or_gt_of_ne hne).resolve_right (fun hh => hc (sub_eq_zero.mpr (hk _ hh).symm))
  exact exp_littleO (hgap h hlt)

/-- The next larger logarithm and all its gaps grow as soon as
its adjacent gap grows. -/
theorem grows_from_gap (hg : Tendsto (R.G i) g atTop)
    (hp : Tendsto (R.F (prev i)) g atTop)
    (hp' : ∀ j < prev i, Tendsto (R.F (prev i) - R.F j) g atTop) :
    Tendsto (R.F i) g atTop ∧ ∀ j < i, Tendsto (R.F i - R.F j) g atTop := by
  constructor
  · simpa only [G, Pi.sub_apply, sub_add_cancel] using hg.atTop_add_atTop hp
  · intro j hj
    rcases (le_prev hj).eq_or_lt with rfl | h
    · exact hg
    · have hh := hg.atTop_add_atTop (hp' j h)
      change Tendsto (fun a => R.F i a - R.F j a) g atTop
      simpa only [G, Pi.sub_apply, sub_add_sub_cancel] using hh

/-- The divergence and separation assertions of Proposition 4.17
on any fixed forward range, uniformly as the anchor recedes. -/
theorem grows [l.NeBot] (i : Fin (n+1)) :
    Tendsto (R.F i) g atTop ∧ (∀ j < i, Tendsto (R.F i - R.F j) g atTop) ∧
      (L.dep i → R.F i =O[g] R.Z (L.child i)) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      exact ⟨R.eq_zero.symm ▸ R.grows_X L.zero_free, fun _ h => (h.not_ge (Fin.zero_le _)).elim,
        fun h => (L.zero_free h).elim⟩
    have hp := prev_lt h0
    have hpre := ih _ hp
    suffices hg : Tendsto (R.G i) g atTop ∧ (L.dep i → R.F i =O[g] R.Z (L.child i)) by
      obtain ⟨hf, hh⟩ := R.grows_from_gap hg.1 hpre.1 hpre.2.1
      exact ⟨hf, hh, hg.2⟩
    by_cases hi : L.dep i
    · have hk := ih _ (L.child_lt hi)
      have h := R.dep_remainder hi hk.1 hk.2.1
      refine ⟨?_, fun _ => bound_of_remainder h⟩
      by_cases hdep : L.dep (prev i)
      · obtain ⟨k, hki, hkpos, hkcoeff⟩ := L.positive_difference hi hdep hp
        have he := R.dep_difference hi hdep hkcoeff (ih k hki).1 (ih k hki).2.1
        exact grows_of_remainder (Real.tendsto_exp_atTop.comp (ih k hki).1) (sub_pos.mpr hkpos) he
      · have hf : R.F 0 ≤ᶠ[g] R.F (L.child i) := by
          rcases (Fin.zero_le (L.child i)).eq_or_lt with he|he
          · rw [← he]
          exact ((hk.2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
        have he := R.below_last_at hi hdep hf hk.1
        refine grows_of_remainder (Real.tendsto_exp_atTop.comp hk.1) (L.coeff_pos hi) ?_
        rw [G, sub_right_comm]
        exact h.sub he
    refine ⟨?_, fun hd => (hi hd).elim⟩
    have hx := R.grows_X hi
    by_cases hd : L.dep (prev i)
    · have c := L.chain (prev i)
      have hle : R.F (prev i) =o[g] R.T (prev i) := c.lt_tower
        (fun j hj => (ih j (hj.trans_lt hp)).1) (fun j hj => (ih j (hj.trans_lt hp)).2.2)
        (c.endpoints.2.2.2 hd)
      have ht : Tendsto (R.T (prev i)) g atTop :=
        headTower_grows _ (Real.tendsto_exp_atTop.comp (ih _ ((L.root_le _).trans_lt hp)).1)
      rw [G, R.eq_tower hi h0 hd, add_sub_right_comm]
      exact (grows_sub_of_littleO (grows_square ht) (hle.trans (littleO_square ht))).atTop_add_atTop hx
    by_cases hc : L.capped i
    · have hk := ih _ (L.cap_spec hc).1
      have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
        rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
        · rw [← he]
        · exact ((hk.2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
      rw [R.eq_cap hc]
      exact harmonic_grows hx (R.grows_Y he hk.1)
    · rw [R.eq_slow hi h0 hd hc]
      exact hx

private theorem above_zero [l.NeBot] (i : Fin (n+1)) : R.F 0 ≤ᶠ[g] R.F i := by
  rcases (Fin.zero_le i).eq_or_lt with he|he
  · rw [← he]
  exact (((R.grows i).2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h

theorem cap_gap_small [l.NeBot] (hi : L.capped i) : R.G i =o[g] R.Z (L.cap i) :=
  R.cap_gap_at hi (R.above_zero _)

theorem below_last_dependent [l.NeBot] (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hg : Tendsto (R.F (L.child i)) g atTop) :
    R.F (prev i) =o[g] R.Z (L.child i) :=
  R.below_last_at hi hp (R.above_zero _) hg

theorem Z_grows [l.NeBot] (i : Fin (n+1)) : Tendsto (R.Z i) g atTop :=
  Real.tendsto_exp_atTop.comp (R.grows i).1

theorem Z_separated [l.NeBot] (hi : j < i) : R.Z j =o[g] R.Z i :=
  exp_littleO ((R.grows i).2.1 j hi)

theorem dep_ratio [l.NeBot] (hi : L.dep i) :
    Tendsto (fun a => R.F i a / R.Z (L.child i) a) g (𝓝 (L.coeff i (L.child i))) :=
  ratio_of_remainder (R.Z_grows _) (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1)

end Ray
end Layout
end Hilbert16.Flags




