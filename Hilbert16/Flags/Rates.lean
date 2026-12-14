module

public import Hilbert16.Flags.RateBounds

@[expose] public section

/-!
# Separation of the real rates

We induct on the scales, retaining bounds on each logarithm and
each difference. In particular the derivative of a difference
is estimated even when the two logarithmic rates nearly coincide.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

structure Rates (R : L.Ray g) (i : Fin (n+1)) : Prop where
  logRate : RateBounds g (R.F i) (R.D i)
  gaps : ∀ j < i, RateBounds g (R.F i - R.F j) (R.D i - R.D j)

omit [l.NeBot] in
theorem Rates.of_gap (h : Rates R (prev i)) (hg : RateBounds g (R.G i) (R.gapD i)) :
    Rates R i := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa only [G, gapD, sub_add_cancel] using hg.add h.logRate
  · rcases (le_prev hj).eq_or_lt with rfl | hlt
    · exact hg
    · simpa only [G, gapD, sub_add_sub_cancel] using hg.add (h.gaps j hlt)

theorem Rates.W_grows (h : Rates R i) : Tendsto (R.W i) g atTop :=
  (R.Z_grows i).atTop_mul_atTop₀ h.logRate.rate_grows

theorem Rates.W_small (h : Rates R i) (hj : Rates R j) (hlt : j < i) : R.W j =o[g] R.W i := by
  have hd := ((h.gaps j hlt).rate_grows.eventually_ge_atTop 0).mono fun _ he => sub_nonneg.mp he
  exact (R.Z_separated hlt).mul_isBigO (bigO_of_eventuallyLE hj.logRate.rate_grows hd)

namespace Smooth

variable (h : R.Smooth)
include h

theorem eq_dep (hi : L.dep i) : R.D i =ᶠ[g] (∑ j, L.coeff i j • R.W j) + R.bgD i := by
  filter_upwards [h.eq_rule i] with a ha
  simpa only [rateRule, hi, ↓reduceIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using ha

theorem eq_cap (hi : L.capped i) :
    R.gapD i =ᶠ[g] fun a => R.G i a * capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a) := by
  obtain ⟨hlt, hd, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  filter_upwards [h.eq_rule i] with a ha
  simp [gapD, ha, rateRule, hd, h0, hp, hi]

theorem cap_gapD_small (hi : L.capped i) (hr : Rates R (L.cap i)) :
    R.gapD i =o[g] R.W (L.cap i) := by
  have hh : (fun a => capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)) =O[g] R.D (L.cap i) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(R.grows_X (L.cap_spec hi).2.1).eventually_gt_atTop 0,
      hr.logRate.rate_grows.eventually_ge_atTop 1] with a ha hb
    obtain ⟨hlo,hup⟩ := capRate_bounds ha (R.Y_positive i a) hb
    simpa [Real.norm_of_nonneg (zero_le_one.trans hlo), Real.norm_of_nonneg (zero_le_one.trans hb)]
  exact ((R.cap_gap_small hi).mul_isBigO hh).congr' (h.eq_cap hi).symm .rfl

theorem below_last_dependent (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hk : Rates R (L.child i)) : R.D (prev i) =o[g] R.W (L.child i) := by
  have hci := L.child_lt hi
  have he : ∀ j, L.child i ≤ j → j < i → R.D j =o[g] R.W (L.child i) := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hle hj
      rcases hle.eq_or_lt with rfl | hlt
      · have hs := (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (R.Z_grows (L.child i))
        exact (hs.mul_isBigO (isBigO_refl (R.D (L.child i)) g)).congr_left fun _ => one_mul _
      · have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
        have hcap := (L.caps_range hi hp).2 j hlt hj
        have hh : Rates R (L.cap j) := by rwa [L.cap_eq hcap]
        have hgap := h.cap_gapD_small ⟨i, hcap⟩ hh
        rw [L.cap_eq hcap] at hgap
        have h' := hgap.add (ih _ hpre (le_prev hlt) (hpre.trans hj))
        simpa only [gapD, Pi.sub_apply, sub_add_cancel] using h'
  exact he _ (le_prev hci) (prev_lt ((Fin.zero_le _).trans_lt hci).ne')

theorem dep_remainder (hi : L.dep i) (hr : ∀ j < i, Rates R j) :
    (R.D i - L.coeff i (L.child i) • R.W (L.child i)) =o[g] R.W (L.child i) := by
  have hh := hr _ (L.child_lt hi)
  have he := (h.eq_dep hi).sub (EventuallyEq.rfl (f := L.coeff i (L.child i) • R.W (L.child i)))
  refine IsLittleO.congr' ?_ he.symm .rfl
  refine dominant_sum (littleO_of_bounded (h.bounded _ hi) hh.W_grows) ?_
  intro j hj hc
  have hlt := lt_of_le_of_ne (L.coeff_le_child hc) hj
  exact hh.W_small (hr _ (hlt.trans (L.child_lt hi))) hlt

theorem dep_difference (hi : L.dep i) (hj : L.dep j)
    (hk : ∀ t > k, L.coeff j t = L.coeff i t)
    (hr : ∀ y ≤ k, Rates R y) :
    (R.D i - R.D j - (L.coeff i k - L.coeff j k) • R.W k) =o[g] R.W k := by
  let c := fun u => L.coeff i u - L.coeff j u
  have he : R.D i - R.D j =ᶠ[g] (∑ u, c u • R.W u) + (R.bgD i - R.bgD j) := by
    refine ((h.eq_dep hi).sub (h.eq_dep hj)).trans (EventuallyEq.of_eq ?_)
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    abel
  refine IsLittleO.congr' ?_ (he.sub (EventuallyEq.rfl (f := c k • R.W k))).symm .rfl
  refine dominant_sum (littleO_of_bounded ((h.bounded _ hi).sub (h.bounded _ hj))
    (hr _ le_rfl).W_grows) ?_
  intro y hne hc
  have hlt := (lt_or_gt_of_ne hne).resolve_right (fun hh => hc (sub_eq_zero.mpr (hk _ hh).symm))
  exact (hr _ le_rfl).W_small (hr _ hlt.le) hlt

theorem cap_bounds (hi : L.capped i) (hr : Rates R (L.cap i)) :
    RateBounds g (R.G i) (R.gapD i) := by
  have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
    rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
    · rw [← he]
    · exact ((hr.gaps _ he).grows.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hh := hr.logRate.harmonic (R.grows_X (L.cap_spec hi).2.1)
    (R.grows_Y he hr.logRate.grows) (R.cap_floor he)
  have hd := h.eq_cap hi
  rw [R.eq_cap hi] at hd ⊢
  exact hh.congr_rate hd.symm

theorem tower_bounds (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i))
    (hr : ∀ j < i, Rates R j) : RateBounds g (R.G i) (R.gapD i) := by
  have hc := L.chain (prev i)
  have hk := (hr _ ((L.root_le _).trans_lt (prev_lt h0))).logRate
  have hp := (hr _ (prev_lt h0)).logRate
  have hlt : R.F (prev i) =o[g] R.T (prev i) := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hd)
  have ht : Tendsto (R.T (prev i)) g atTop := headTower_grows _ (R.Z_grows _)
  have ht' : R.towerD (prev i) =o[g] R.T (prev i) := hk.tower_rate _
  have hpos : ∀ᶠ a in g, 1 ≤ R.towerD (prev i) a := by
    filter_upwards [hk.grows.eventually_ge_atTop 0, hk.rate_grows.eventually_ge_atTop 1] with a ha hb
    exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans (towerRate_two_le _ ha)) hb
  have hb := (hp.tower_gap ht hlt ht' hpos).add (RateBounds.self (R.grows_X hi))
  rw [G, R.eq_tower hi h0 hd, add_sub_right_comm]
  refine hb.congr_rate ?_
  filter_upwards [h.eq_rule i] with a ha
  simp only [gapD, Pi.sub_apply, Pi.add_apply, ha, rateRule, hi, h0, hd, ↓reduceIte]
  abel

theorem dependent_bounds (hi : L.dep i) (hr : ∀ j < i, Rates R j) :
    RateBounds g (R.G i) (R.gapD i) := by
  have h0 : i ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hp : L.dep (prev i)
  · obtain ⟨k, hk, hc, he⟩ := L.positive_difference hi hp (prev_lt h0)
    exact RateBounds.dependent (sub_pos.mpr hc) (hr k hk).logRate
      (R.dep_difference hi hp he (R.grows k).1 (R.grows k).2.1)
      (h.dep_difference hi hp he (fun j hj => hr j (hj.trans_lt hk)))
  · have hk := hr _ (L.child_lt hi)
    refine RateBounds.dependent (L.coeff_pos hi) hk.logRate ?_ ?_
    · rw [G, sub_right_comm]
      exact (R.dep_remainder hi hk.logRate.grows (R.grows _).2.1).sub
        (R.below_last_dependent hi hp hk.logRate.grows)
    · rw [gapD, sub_right_comm]
      exact (h.dep_remainder hi hr).sub (h.below_last_dependent hi hp hk)

/-- The rates and all rate gaps diverge uniformly and satisfy
the one-half lower bound in Proposition 4.17. The upper bound
here is little-o of the square, sufficient for the level-two
correction and for comparing the real parts of later scales. -/
theorem rates (i : Fin (n+1)) : R.Rates i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      refine ⟨(RateBounds.self (R.grows 0).1).congr_rate ?_, fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      rw [R.eq_zero]
      filter_upwards [h.eq_rule 0] with a ha
      simp [ha, rateRule, L.zero_free]
    refine (ih _ (prev_lt h0)).of_gap ?_
    by_cases hi : L.dep i
    · exact h.dependent_bounds hi ih
    by_cases hp : L.dep (prev i)
    · exact h.tower_bounds hi h0 hp ih
    by_cases hc : L.capped i
    · exact h.cap_bounds hc (ih _ (L.cap_spec hc).1)
    rw [R.eq_slow hi h0 hp hc]
    refine (RateBounds.self (R.grows_X hi)).congr_rate ?_
    filter_upwards [h.eq_rule i] with a ha
    simp [gapD, ha, rateRule, hi, h0, hp, hc]

theorem D_grows (i : Fin (n+1)) : Tendsto (R.D i) g atTop := (h.rates i).logRate.rate_grows

theorem D_gap_grows (hj : j < i) : Tendsto (R.D i - R.D j) g atTop :=
  ((h.rates i).gaps j hj).rate_grows

theorem dep_D_ratio (hi : L.dep i) :
    Tendsto (fun a => R.D i a / R.W (L.child i) a) g (𝓝 (L.coeff i (L.child i))) :=
  ratio_of_remainder (h.rates _).W_grows (h.dep_remainder hi (fun j _ => h.rates j))

end Smooth
end Hilbert16.Flags.Layout.Ray
