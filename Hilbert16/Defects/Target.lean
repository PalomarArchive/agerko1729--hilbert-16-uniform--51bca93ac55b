module

public import Hilbert16.Defects.Transport

@[expose] public section

/-! The logarithmic shift of a relevant target and bounded-slope transport. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma eventual_window (C R : ℝ) : ∀ᶠ x : ℝ in atTop,
    C + Real.log (1 + x ^ 2) ≤ Real.sqrt x / 8 ∧ 2 * R ≤ x ^ 2 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * R),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (16 * (C + Real.log 2))] with x hx hx₁ hR hC
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.log_nonneg hx₁)] at hx
  have hu : Real.log (1 + x ^ 2) ≤ Real.log 2 + 2 * Real.log x := by
    calc
      _ ≤ Real.log (2 * x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  exact ⟨by linarith, by nlinarith⟩

variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}

def shiftCost (C R : ℝ) := Real.exp 2 * (R * C + 1)

lemma bounded_transport {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hslope : g.speed v ≤ R * τ.speed v)
    (hshift : τ.val v - τ.val u ≤ C + Real.log (1 + τ.speed v / g.speed v))
    (hwin : C + Real.log (1 + τ.val v ^ 2) ≤ Real.sqrt (τ.val v) / 8)
    (hlarge : 2 * R ≤ τ.val v ^ 2) :
    τ.val v ≤ 2 * τ.val u ∧ g.val v - g.val u ≤ shiftCost C R ∧
      g.weight v ≤ Real.exp (1 + shiftCost C R) * g.weight u := by
  have hp := g.speed_pos hv
  have hm := τ.speed_pos hv
  have hτ := τ.pos hu
  have hh : 0 ≤ shiftCost C R := by unfold shiftCost; positivity
  rcases le_total v u with hvu | huv
  · exact ⟨by linarith [τ.mono hs hv hu hvu], by linarith [g.mono hs hv hu hvu],
      (g.weight_mono hs hv hu hvu).trans
        (le_mul_of_one_le_left (g.weight_pos hu).le (Real.one_le_exp (by linarith)))⟩
  have hw : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8 := by
    refine (hshift.trans ?_).trans hwin
    have hb := (div_le_self hm.le (g.fast hv)).trans (τ.upper_sq hv)
    gcongr
  have hg : g.val v ≤ τ.val v ^ 4 := by
    nlinarith [g.lower v hv, mul_le_mul_of_nonneg_left (τ.upper_sq hv) hR,
      mul_le_mul_of_nonneg_right hlarge (sq_nonneg (τ.val v))]
  have hq := gap_loss τ g hs hu hv huv hw hg
  have hlog : (g.speed v / τ.speed v) * Real.log (1 + τ.speed v / g.speed v) ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < 1 + τ.speed v / g.speed v by positivity)
    calc
      _ ≤ (g.speed v / τ.speed v) * (τ.speed v / g.speed v) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  have hgap : g.val v - g.val u ≤ shiftCost C R := by
    unfold shiftCost
    refine hq.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left hshift (div_nonneg hp.le hm.le),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mpr hslope) hC]
  refine ⟨by nlinarith [τ.large v hv, Real.sq_sqrt (τ.pos hv).le], hgap, ?_⟩
  have hspeed := (rate_compare τ g hs hu hv huv hw hg).1
  rw [g.weight_eq hv, g.weight_eq hu, ← Real.exp_add, Real.exp_le_exp]
  have h := Real.log_le_log (g.speed_pos hu) hspeed
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at h
  linarith

/-- Size and relevance of an uncorrected collar target. -/
lemma shift_of_relevant {a x X Y p μ c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ)
    (hp : 0 < p) (hm : 0 < μ) (ha : c * Real.exp Y * p / (p + μ) ≤ a)
    (hr : ρ * a ≤ x) (hx : x ≤ C * Real.exp X) :
    Y - X ≤ Real.log (C / (ρ * c)) + Real.log (1 + μ / p) := by
  have he : Real.exp Y ≤ (C / (ρ * c)) * (1 + μ / p) * Real.exp X := by
    have := (mul_le_mul_of_nonneg_left ha hρ.le).trans (hr.trans hx)
    field_simp at this ⊢
    linarith
  have h := Real.log_le_log (Real.exp_pos Y) he
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  linarith

lemma shift_of_central {a x X Y η c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ : 0 < ρ) (hη : 0 < η) (ha : c * Real.exp Y ≤ a)
    (hr : ρ * a ≤ x) (hx : x ≤ C * Real.exp X * η) :
    Y - X ≤ Real.log (C / (ρ * c)) + Real.log η := by
  have he : Real.exp Y ≤ (C / (ρ * c)) * η * Real.exp X := by
    have := (mul_le_mul_of_nonneg_left ha hρ.le).trans (hr.trans hx)
    field_simp
    linarith
  have h := Real.log_le_log (Real.exp_pos Y) he
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  linarith

end Hilbert16.Defects
