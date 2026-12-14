module

public import Hilbert16.Interior.Bounds

@[expose] public section

/-! # Integrated scalar costs and strict barriers for Lemma 13.2 -/

namespace Hilbert16.Interior
open Dulac Filter Set Function
noncomputable section

/-- A nonnegative rate and its primitive on the unit time interval. -/
structure Cost where
  rate : ℝ → ℝ
  primitive : ℝ → ℝ
  zero : primitive 0 = 0
  positive : ∀ t ∈ Time, 0 ≤ rate t
  ode : ∀ t ∈ Time, HasDerivAt primitive (rate t) t

theorem Cost.monotone (A : Cost) : MonotoneOn A.primitive Time :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t h => (A.ode t h).continuousAt.continuousWithinAt)
    (fun t h => (A.ode t (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun t h => (A.ode t (interior_subset h)).deriv.symm ▸ A.positive t (interior_subset h))

theorem Cost.bounds (A : Cost) {t : ℝ} (ht : t ∈ Time) :
    0 ≤ A.primitive t ∧ A.primitive t ≤ A.primitive 1 :=
  ⟨A.zero ▸ A.monotone (left_mem_Icc.mpr zero_le_one) ht ht.1,
    A.monotone ht (right_mem_Icc.mpr zero_le_one) ht.2⟩

def Cost.const (c : ℝ) (h : 0 ≤ c) : Cost where
  rate _ := c
  primitive t := c*t
  zero := mul_zero _
  positive _ _ := h
  ode t _ := by simpa using (hasDerivAt_id t).const_mul c

def Cost.integrate (f : ℝ → ℝ) (h : ContinuousOn f Time) (hf : ∀ t ∈ Time, 0 ≤ f t) : Cost where
  rate := f
  primitive t := ∫ s in 0..t, f (max 0 (min 1 s))
  zero := by simp
  positive := hf
  ode t ht := by
    have hg : Continuous (fun s => f (max 0 (min 1 s))) :=
      h.comp_continuous (by fun_prop) (fun _ => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩)
    have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    simpa [ht.1,ht.2] using hd

theorem Cost.integrate_value (f : ℝ → ℝ) (h : ContinuousOn f Time) (hf : ∀ t ∈ Time, 0 ≤ f t) :
    (Cost.integrate f h hf).primitive 1 = ∫ s in (0:ℝ)..1, f s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  simp [hs.1,hs.2]

def Majorizes (F : Plane → ℝ) (r : ℝ) (A B : Cost) :=
  ∀ t ∈ Time, ∀ s ∈ Icc 0 r, F (t,s) ≤ A.rate t+B.rate t*s ∧ -F (t,-s) ≤ A.rate t+B.rate t*s

theorem majorizes_damped {F : Plane → ℝ} {r : ℝ} {A B : Cost} {μ : ℝ → ℝ}
    (hm : ∀ t ∈ Time, 0 ≤ μ t)
    (h : ∀ t ∈ Time, ∀ z : ℝ, |z| ≤ r → |F (t,z)+μ t*z| ≤ A.rate t+B.rate t*|z|) :
    Majorizes F r A B := by
  intro t ht s hs
  have h₁ := h t ht s (by simpa [abs_of_nonneg hs.1] using hs.2)
  have h₂ := h t ht (-s) (by simpa [abs_of_nonneg hs.1] using hs.2)
  have hp := mul_nonneg (hm t ht) hs.1
  rw [abs_of_nonneg hs.1,abs_le] at h₁
  rw [abs_neg,abs_of_nonneg hs.1,abs_le] at h₂
  constructor <;> linarith

theorem solution_of_integrated {F : Plane → ℝ} {r u : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) {A B : Cost} (hm : Majorizes F r A B)
    (hs : (|u|+A.primitive 1)*Real.exp (B.primitive 1) < r) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,z t)) t ∧ |z t| < r := by
  let ε := (r / Real.exp (B.primitive 1)-(|u|+A.primitive 1))/4
  have hr' := (lt_div_iff₀ (Real.exp_pos _)).mpr hs
  have he : 0 < ε := by unfold ε; linarith
  let a := fun t => |u|+A.primitive t+ε*(1+t)
  let b := fun t => a t*Real.exp (B.primitive t)
  let b' := fun t => (A.rate t+ε)*Real.exp (B.primitive t)+B.rate t*b t
  have ha' (t) (ht : t ∈ Time) : HasDerivAt a (A.rate t+ε) t := by
    simpa [a] using ((A.ode t ht).const_add |u|).fun_add (((hasDerivAt_id t).const_add 1).const_mul ε)
  have hb (t) (ht : t ∈ Time) : HasDerivAt b (b' t) t ∧ 0 ≤ b t ∧ b t < r := by
    have hA := A.bounds ht
    have hB := B.bounds ht
    have h₀ : 0 ≤ a t := by unfold a; nlinarith [abs_nonneg u,ht.1]
    have h₁ : a t < r/Real.exp (B.primitive 1) := by
      have hv := mul_le_mul_of_nonneg_left ht.2 he.le
      unfold a
      have hv' : 4*ε = r/Real.exp (B.primitive 1)-(|u|+A.primitive 1) := by unfold ε; ring
      linarith
    refine ⟨?_,mul_nonneg h₀ (Real.exp_pos _).le,
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB.2) h₀).trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp h₁)⟩
    simpa [b,b',mul_comm,mul_left_comm,mul_assoc] using (ha' _ ht).fun_mul (B.ode _ ht).exp
  have hu : |u| ≤ b 0 := by simp [a,b,A.zero,B.zero,he.le]
  have hh t (ht : t ∈ Time) : F (t,b t) < b' t ∧ -F (t,-b t) < b' t := by
    obtain ⟨h₁,h₂⟩ := hm _ ht _ ⟨(hb _ ht).2.1,(hb _ ht).2.2.le⟩
    have hi : 1 ≤ Real.exp (B.primitive t) := by simpa using Real.exp_le_exp.mpr (B.bounds ht).1
    have hv := le_mul_of_one_le_right (add_nonneg (A.positive _ ht) he.le) hi
    unfold b'
    constructor <;> linarith
  obtain ⟨z,h₀,hz⟩ := solution_of_barrier hr ha hu hb (fun _ h => (hh _ h).1) (fun _ h => (hh _ h).2)
  exact ⟨z,h₀,fun _ h => ⟨(hz _ h).1,(hz _ h).2.trans_lt (hb _ h).2.2⟩⟩

end
end Hilbert16.Interior
