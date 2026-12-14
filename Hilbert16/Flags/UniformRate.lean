module

public import Hilbert16.Flags.RealJets

@[expose] public section

/-!
# A common adjacent-gap constant

The threshold may depend on the tests and backstep. The
constant multiplying the smaller rate is absolute.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

namespace Ray.Smooth

variable (h : R.Smooth)
include h

theorem rate_order (hj : j ≤ i) : R.D j ≤ᶠ[g] R.D i := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact Eventually.of_forall fun _ => le_rfl
  exact ((h.D_gap_grows hlt).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h

theorem leading_gap (hi : L.dep i) :
    ∃ k < i, ∃ c : ℝ, 0 < c ∧ (R.G i - c • R.Z k) =o[g] R.Z k ∧
      (R.gapD i - c • R.W k) =o[g] R.W k := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    exact ⟨k,hk,_,sub_pos.mpr hc,R.dep_difference hi hj he (R.grows k).1 (R.grows k).2.1,
      h.dep_difference hi hj he (fun t _ => h.rates t)⟩
  refine ⟨_,L.child_lt hi,_,L.coeff_pos hi,?_,?_⟩
  · rw [G,sub_right_comm]
    exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub
      (R.below_last_dependent hi hj (R.grows _).1)
  rw [gapD,sub_right_comm]
  exact (h.dep_remainder hi (fun t _ => h.rates t)).sub (h.below_last_dependent hi hj (h.rates _))

theorem adjacent_eight (h0 : i ≠ 0) : ∀ᶠ a in g, R.gapD i a ≤ 8 * R.G i a * R.D (prev i) a := by
  have hp := prev_lt h0
  have hg : ∀ᶠ a in g, 0 ≤ R.G i a := ((R.grows i).2.1 _ hp).eventually_ge_atTop 0
  have hd := (h.D_grows (prev i)).eventually_ge_atTop 1
  by_cases hi : L.dep i
  · obtain ⟨k,hk,c,hc,hx,hy⟩ := h.leading_gap hi
    have hx := (controls_of_remainder hc (R.Z_grows k) hx).1
    have hy := (controls_of_remainder hc (h.rates k).W_grows hy).1
    filter_upwards [hx,hy,h.rate_order (le_prev hk),hd,hg] with a hx hy hl hd hg
    calc
      _ ≤ 2*c*R.W k a := hy.2
      _ ≤ (2*c*R.Z k a)*R.D (prev i) a := by
        rw [W,Pi.mul_apply,← mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (mul_nonneg (by positivity) (R.Z_pos _ _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by linarith)
  by_cases hj : L.dep (prev i)
  · let p := prev i
    have hch := L.chain p
    have ht : Tendsto (R.T p) g atTop := headTower_grows _ (R.Z_grows _)
    have hlt : R.F p =o[g] R.T p := hch.lt_tower
      (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hch.endpoints.2.2.2 hj)
    have he := (hlt.trans (littleO_square ht)).bound (by norm_num : (0:ℝ)<1/2)
    filter_upwards [hd,hg,he,(h.towerD_small hj).bound one_pos,h.eq_rule i,
      (R.grows_X hi).eventually_ge_atTop 0] with a hd hg he ht hr hx
    change ‖R.F (prev i) a‖ ≤ 1/2 * ‖R.T (prev i) a^2‖ at he
    rw [Real.norm_of_nonneg (sq_nonneg _)] at he
    have hd0 := zero_le_one.trans hd
    rw [one_mul,Real.norm_of_nonneg hd0] at ht
    have heq : R.G i a = R.T (prev i) a ^ 2 + R.X i a - R.F (prev i) a := by
      rw [G,R.eq_tower hi h0 hj]; rfl
    have ht' : R.T (prev i) a^2 ≤ 2 * R.G i a := by linarith [le_of_abs_le he]
    have hx' : R.X i a ≤ R.G i a := by linarith [le_of_abs_le he,sq_nonneg (R.T (prev i) a)]
    simp only [gapD,Pi.sub_apply,hr,rateRule,hi,h0,hj,↓reduceIte]
    have hh := mul_le_mul_of_nonneg_left (le_of_abs_le ht) (sq_nonneg (R.T (prev i) a))
    have hu := mul_le_mul_of_nonneg_right ht' hd0
    linarith only [hh,hu,hx',hd0,hg,le_mul_of_one_le_right hg hd]
  by_cases hc : L.capped i
  · filter_upwards [hg,hd,h.eq_cap hc,(R.grows_X hi).eventually_gt_atTop 0,
      (h.D_grows (L.cap i)).eventually_ge_atTop 1,h.rate_order (le_prev (L.cap_spec hc).1)]
      with a hg hd he hx hk hl
    rw [he]
    have hh := (capRate_bounds hx (R.Y_positive i a) hk).2.trans hl
    linarith only [mul_le_mul_of_nonneg_left hh hg,mul_nonneg hg (zero_le_one.trans hd)]
  filter_upwards [hg,hd,h.eq_rule i] with a hg hd he
  have hh : R.gapD i a = R.G i a := by simp [gapD,R.eq_slow hi h0 hj hc,he,rateRule,hi,h0,hj,hc]
  rw [hh]
  linarith only [le_mul_of_one_le_right hg hd,hg]

end Ray.Smooth

theorem forward_adjacent_eight (L : Layout f l n) (B M : ℝ) (h0 : i ≠ 0) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        8 * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u :=
  L.packets_iff.mp ((L.forward_smooth B M).adjacent_eight h0)

end Hilbert16.Flags.Layout
