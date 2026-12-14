module

public import Hilbert16.Flags.Angular

@[expose] public section

/-!
# The speed of an adjacent gap

This estimate is needed even for gaps much larger than the
smaller logarithm. At a tower step the logarithmic derivative
of the tower is negligible compared with the smaller rate.
-/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

theorem Z_child (R : L.Ray g) (hi : L.dep i) : R.Z (L.child i) =O[g] R.F i :=
  (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _)
    (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1)).2

theorem F_bigO (R : L.Ray g) (hj : j ≤ i) : R.F j =O[g] R.F i := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact isBigO_refl _ _
  exact bigO_of_eventuallyLE (R.grows _).1
    ((((R.grows _).2.1 j hlt).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h)

theorem tower_terms (R : L.Ray g) (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i)) :
    square (R.T (prev i)) =O[g] R.G i ∧ R.X i =O[g] R.G i ∧ R.F (prev i) =O[g] R.G i := by
  let p := prev i
  have hc := L.chain p
  have ht := headTower_grows (L.depth p-1) (R.Z_grows (L.root p))
  have hp : R.F p =o[g] R.T p := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hd)
  have hs : R.F p =o[g] square (R.T p) := hp.trans (littleO_square ht)
  have hh : ∀ᶠ a in g, R.T p a ^ 2 ≤ 2 * R.G i a ∧ R.X i a ≤ R.G i a := by
    filter_upwards [hs.bound (by norm_num : (0:ℝ)<1/2), (R.grows_X hi).eventually_ge_atTop 0]
      with a ha hx
    rw [Real.norm_of_nonneg (sq_nonneg _)] at ha
    have he := le_of_abs_le ha
    have hg : R.G i a = R.T p a ^ 2 + R.X i a - R.F p a := by rw [G,R.eq_tower hi h0 hd]; rfl
    exact ⟨by linarith,by linarith [sq_nonneg (R.T p a)]⟩
  have hz : square (R.T p) =O[g] R.G i := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hh] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ha.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)
  exact ⟨hz,bigO_of_eventuallyLE (R.grows_X hi) (hh.mono fun _ h => h.2),hs.isBigO.trans hz⟩

namespace Smooth

variable (h : R.Smooth)
include h

theorem W_child (hi : L.dep i) : R.W (L.child i) =O[g] R.D i :=
  (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2

theorem tower_below {m : ℕ} (hc : L.Chain i k m) (hm : 0 < m) :
    (fun a => towerValue (m-1) (R.F k a)) =o[g] R.Z i ∧
    (fun a => towerRate (m-1) (R.F k a) * R.D k a) =o[g] R.D i := by
  induction hc with
  | free _ => exact (lt_irrefl _ hm).elim
  | @step i k m hd hc ih =>
    simp only [Nat.add_sub_cancel]
    cases m with
    | zero =>
      cases hc
      have hs := (square_bigO (R.Z_child hd)).trans_isLittleO (sq_exp_littleO (R.grows i).1)
      have hr := (littleO_mul_grows (R.D (L.child i)) (R.Z_grows _)).trans_isBigO (h.W_child hd)
      exact ⟨hs,(hr.const_mul_left (2:ℝ)).congr_left fun _ => by simp [towerRate]⟩
    | succ m =>
      obtain ⟨ht,hr⟩ := ih (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at ht hr
      have hh := exp_littleO (grows_sub_of_littleO (R.grows i).1 (ht.trans_isBigO (R.Z_child hd)))
      refine ⟨hh.congr_left (fun _ => (towerValue_succ ..).symm),?_⟩
      refine ((ht.mul_isBigO hr.isBigO).trans_isBigO (h.W_child hd)).congr_left fun a => ?_
      rw [towerRate_succ]
      ring

theorem towerD_small (hd : L.dep i) : R.towerD i =o[g] R.D i :=
  (h.tower_below (L.chain i) ((L.chain i).endpoints.2.2.2 hd)).2

/-- The last estimate of (4.3), used at central targets in §5. -/
theorem adjacent_rate (h0 : i ≠ 0) : R.gapD i =O[g] (R.G i * R.D (prev i)) := by
  have hp := prev_lt h0
  have hg : Tendsto (R.G i) g atTop := (R.grows i).2.1 _ hp
  have hmul : R.G i =O[g] (R.G i * R.D (prev i)) := by
    rw [mul_comm]
    exact (littleO_mul_grows _ (h.D_grows _)).isBigO
  by_cases hi : L.dep i
  · have hdep : ∃ k < i, R.gapD i =O[g] R.W k ∧ R.Z k =O[g] R.G i := by
      by_cases he : L.dep (prev i)
      · obtain ⟨k,hk,hc,hh⟩ := L.positive_difference hi he hp
        exact ⟨k,hk,bound_of_remainder (h.dep_difference hi he hh (fun t _ => h.rates t)),
          (controls_of_remainder (sub_pos.mpr hc) (R.Z_grows k)
            (R.dep_difference hi he hh (R.grows _).1 (R.grows _).2.1)).2⟩
      have hh : (R.G i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
        rw [G,sub_right_comm]
        exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub
          (R.below_last_dependent hi he (R.grows _).1)
      exact ⟨_,L.child_lt hi,(h.gap_bigO hp).trans
        (bound_of_remainder (h.dep_remainder hi (fun j _ => h.rates j))),
        (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _) hh).2⟩
    obtain ⟨k,hk,hd,hz⟩ := hdep
    exact hd.trans (hz.mul (h.D_bigO (le_prev hk)))
  by_cases hd : L.dep (prev i)
  · obtain ⟨hv,hx,_⟩ := R.tower_terms hi h0 hd
    have hh := ((hv.const_mul_left (2:ℝ)).mul (h.towerD_small hd).isBigO).add (hx.trans hmul)
    have hp' := (littleO_mul_grows (R.D (prev i)) hg).isBigO
    refine (hh.sub hp').congr' ?_ .rfl
    filter_upwards [h.eq_rule i] with a ha
    simp only [gapD,Pi.sub_apply,ha,rateRule,hi,h0,hd,↓reduceIte,square]
  by_cases hc : L.capped i
  · have hl := (h.D_bigO (le_prev (L.cap_spec hc).1))
    have hh : (fun a => capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)) =O[g] R.D (L.cap i) := by
      refine IsBigO.of_bound' ?_
      filter_upwards [(R.grows_X hi).eventually_gt_atTop 0, (h.D_grows (L.cap i)).eventually_ge_atTop 1]
        with a hx hd
      obtain ⟨hlo,hup⟩ := capRate_bounds hx (R.Y_positive i a) hd
      simpa only [Real.norm_of_nonneg (zero_le_one.trans hlo),Real.norm_of_nonneg (zero_le_one.trans hd)]
    exact ((isBigO_refl (R.G i) g).mul (hh.trans hl)).congr' (h.eq_cap hc).symm .rfl
  refine hmul.congr' ?_ .rfl
  filter_upwards [h.eq_rule i] with a ha
  simp [gapD,R.eq_slow hi h0 hd hc,ha,rateRule,hi,h0,hd,hc]

end Smooth
end Hilbert16.Flags.Layout.Ray
