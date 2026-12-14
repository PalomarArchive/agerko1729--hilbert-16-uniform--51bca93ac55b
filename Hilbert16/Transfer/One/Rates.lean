module

public import Hilbert16.Transfer.One.Estimate

@[expose] public section

/-! Comparison of the modulus and real part of a complex layer
parameter with a reference scale and its real part. -/

noncomputable section

open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion

variable {X : Type*} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}

structure Domain (l : Filter X) (Q : X → ℂ) : Prop where
  large : Tendsto (fun x => ‖Q x‖) l atTop
  cone : Tendsto (fun x => (Q x).re / Real.log (2+‖Q x‖)) l atTop

lemma Domain.build (hv : Tendsto V l atTop) (hs : Subexponential l V Q) (hd : 0 < d)
    (hb : ∀ᶠ x in l, d * V x ≤ (Q x).re) : Domain l Q := by
  refine ⟨tendsto_atTop_mono' l (hb.mono fun _ h =>
    h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (hv.const_mul_atTop hd),?_⟩
  refine tendsto_atTop.mpr fun C => ?_
  have ha : 0 < |C|+1 := by positivity
  filter_upwards [hb,hs.log_bound hv (div_pos hd ha)] with x hb hx
  have hp := Real.log_pos (show 1 < 2+‖Q x‖ by linarith [norm_nonneg (Q x)])
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hx
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]

/-- V is the real part of the current scale and W its modulus. -/
structure Rates (l : Filter X) (V W : X → ℝ) (Q : X → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  large : Tendsto V l atTop
  shape : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ 2*ρ*W x
  leading : ∀ c < ρ, ∀ᶠ x in l, c*V x ≤ (Q x).re
  growth : Subexponential l V Q
  narrow : ∀ c > (0:ℝ), ∀ᶠ x in l, V x ≤ c*W x

namespace Rates
variable (R : Rates l V W Q ρ)
include R

lemma domain : Domain l Q := Domain.build R.large R.growth (half_pos R.pos) (R.leading _ (half_lt_self R.pos))

lemma width : Tendsto W l atTop := by
  have h := R.narrow _ one_pos
  simp only [one_mul] at h
  exact tendsto_atTop_mono' _ h R.large

lemma action (hc : 0 < c) (hd : d < c * ρ) : Estimate l V (weight Q (-c)) d := by
  refine weight_bound ?_
  have hp : d/c < ρ := (div_lt_iff₀ hc).mpr (by rwa [mul_comm])
  filter_upwards [R.leading _ hp] with x hx
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hx
  linarith

lemma bounded (hc : 0 ≤ c) : ∀ᶠ x in l, ‖weight Q (-c) x‖ ≤ 1 := by
  filter_upwards [R.leading 0 R.pos] with x h
  rw [zero_mul] at h
  rw [norm_weight,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) h

lemma flat (hF : Decays l W F) (d : ℝ) : Estimate l V F d := by
  obtain ⟨c,hc,B,h⟩ := hF
  have ht : 0 < |d|+1 := by positivity
  refine ⟨B,?_⟩
  filter_upwards [h,R.narrow _ (div_pos hc ht),R.large.eventually_ge_atTop 0] with x h hn hv
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at hn
  linarith only [hn,hv,mul_le_mul_of_nonneg_right (le_abs_self d) hv]

lemma modulus_flat (hc : 0 < c) (d : ℝ) :
    Estimate l V (fun x => (Real.exp (-c*‖Q x‖):ℂ)) d := by
  apply R.flat
  refine ⟨c*(ρ/2),mul_pos hc (half_pos R.pos),0,?_⟩
  filter_upwards [R.shape] with x h
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h.1 hc.le]

lemma error (hc : 0 < c) (hγ : 0 < γ) (hd : d < γ*ρ) (N : ℕ)
    (h : ∀ᶠ x in l, ‖F x‖ ≤ B * ((1+‖Q x‖)^N * Real.exp (-γ*(Q x).re) + Real.exp (-c*‖Q x‖))) :
    Estimate l V F d := by
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  have hv := R.large.eventually_ge_atTop 0
  let S := fun x => ((1+‖Q x‖:ℝ):ℂ)
  have hs : Subexponential l V S := by
    have h₁ : Subexponential l V (fun _ => (1:ℂ)) :=
      .bounded (C := 1) (Eventually.of_forall fun _ => by simp) hv
    have he : S = (fun _ => (1:ℂ)) + (fun x => (‖Q x‖:ℂ)) := by ext; simp [S]
    rw [he]
    exact h₁.add R.growth.of_norm
  have hb : ∀ᶠ _ in l, ‖(B:ℂ)‖ ≤ |B| := Eventually.of_forall fun _ => by simp
  have ht := ((R.action hγ ha').mul_subexponential (hs.pow hv N) ha).mul_bounded hb
  refine ht.add_bound ((R.modulus_flat hc d).mul_bounded hb) ?_
  filter_upwards [h] with x hx
  simp only [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,norm_weight,S,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+‖Q x‖ by positivity),abs_of_pos (Real.exp_pos _)]
  rw [← mul_add]
  exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end Rates

end Hilbert16.Transfer.One

