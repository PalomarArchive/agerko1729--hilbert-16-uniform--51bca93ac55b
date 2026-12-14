module

public import Hilbert16.Interior.Layer

@[expose] public section

/-! # Power weights in the logarithmic clock of a nonvanishing box -/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

def peak (e : Bool) (u : Plane) := if e then u.1 else u.2

def rate (e : Bool) (r : ℝ) := if e then -r else r

def wave (e : Bool) (r t : ℝ) := Real.exp (rate e r*t)

def primitive (e : Bool) (r t : ℝ) := if r = 0 then t else wave e r t / rate e r

def charge (r L : ℝ) := if r = 0 then L else (1-Real.exp (-(r*L)))/r

theorem wave_zero (e : Bool) (t : ℝ) : wave e 0 t = 1 := by simp [wave,rate]

theorem wave_positive (e : Bool) (r t : ℝ) : 0 < wave e r t := Real.exp_pos _

theorem wave_layer (e : Bool) (r a L s : ℝ) :
    wave e r (a+L*s) = wave e r (peak e (a,a+L)) * layer e r L s := by
  unfold wave layer
  rw [← Real.exp_add]
  congr 1
  cases e <;> simp [peak,rate,side] <;> ring

theorem analytic_wave {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
    (e : Bool) (r : ℝ) {t : P → ℝ} (h : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun p => wave e r (t p)) x :=
  (analyticAt_const.mul h).rexp'

theorem analytic_peak (e : Bool) (z : Plane) : AnalyticAt ℝ (peak e) z := by
  cases e
  · exact analyticAt_snd
  exact analyticAt_fst

theorem primitive_deriv (e : Bool) (r t : ℝ) :
    HasDerivAt (primitive e r) (wave e r t) t := by
  by_cases he : r = 0
  · subst r
    unfold primitive
    simpa [wave_zero] using hasDerivAt_id' t
  have hn : rate e r ≠ 0 := by cases e <;> simp [rate,he]
  have h := (((hasDerivAt_id' t).const_mul (rate e r)).exp).div_const (rate e r)
  unfold primitive
  simpa [he,wave,hn] using h

theorem primitive_sub (e : Bool) (r a b : ℝ) :
    primitive e r b - primitive e r a = wave e r (peak e (a,b)) * charge r (b-a) := by
  by_cases he : r = 0
  · simp [he,primitive,charge,wave_zero]
  have ha := wave_layer e r a (b-a) 0
  have hb := wave_layer e r a (b-a) 1
  have h : a + (b-a) = b := by ring
  simp only [primitive,charge,ite_eq_right he]
  simp only [mul_zero,add_zero,mul_one,h] at ha hb
  cases e
  · simp only [peak,Bool.false_eq_true,↓reduceIte,layer,side,sub_zero,mul_one] at ha
    simp only [peak,rate,Bool.false_eq_true,↓reduceIte,ha]
    ring
  simp only [peak,↓reduceIte,layer,side,mul_one] at hb
  simp only [peak,rate,↓reduceIte,hb]
  ring

theorem charge_mono (r : ℝ) (hr : 0 ≤ r) : Monotone (charge r) := by
  intro a b hab
  by_cases he : r = 0
  · simpa [he,charge]
  simp only [charge,ite_eq_right he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab hr))) _) hr

theorem charge_short {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (h₁ : L ≤ 1) :
    L * Real.exp (-r) ≤ charge r L := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [charge]
  rw [charge,ite_eq_right hr.ne',le_div_iff₀ hr]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hr.le h₁))
  have he' := mul_le_mul_of_nonneg_left he (mul_nonneg hr.le hL)
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r*L)) (Real.exp_pos (-(r*L))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

theorem charge_bound {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) :
    min L 1 * Real.exp (-r) ≤ charge r L :=
  (charge_short hr (le_min hL zero_le_one) (min_le_right _ _)).trans
    (charge_mono r hr (min_le_left _ _))

end
end Hilbert16.Interior
