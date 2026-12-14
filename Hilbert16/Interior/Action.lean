module

public import Hilbert16.Interior.Wave
public import Hilbert16.Interior.Frame

@[expose] public section

/-! # A physical state bin bounds the independent gains (Proposition 12.28) -/

namespace Hilbert16.Interior.Frame

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Frame P}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

/-- The sign of the regular scalar velocity is fixed throughout
a nonvanishing box. No bound on the elapsed physical time
or the length in the logarithmic clock is needed. -/
theorem Regular.action (h : D.Regular p V U) (hrun : Surface.Runs V U x y)
    (e : Bool) (r m B σ : ℝ) (hs : |σ| = 1)
    (hbound : ∀ q ∈ U, (m*B*wave e r (D.time p q))*D.speed p V q ≤
        σ*fderiv ℝ (D.state p) q (V q)) :
    m*(B*wave e r (peak e (D.time p x,D.time p y)))*charge r (D.length p (x,y)) ≤
      |D.state p y-D.state p x| := by
  obtain ⟨T,γ,hT,hx,hy,hγ⟩ := hrun
  let f := fun t : ℝ => σ*D.state p (γ t) - m*B*primitive e r (D.time p (γ t))
  let u := fun q => σ*fderiv ℝ (D.state p) q (V q) -
    m*B*wave e r (D.time p q)*D.speed p V q
  have hd (s) (ht : s ∈ Icc 0 T) : HasDerivAt f (u (γ s)) s := by
    obtain ⟨h',hq⟩ := hγ s ht
    have h₁ := (h.state _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt s h'
    have h₂ := (h.time _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt s h'
    have h₃ := (primitive_deriv e r _).comp s h₂
    refine ((h₁.const_mul σ).sub (h₃.const_mul (m*B))).congr_deriv ?_
    simp [u,Frame.speed,mul_assoc]
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.symm ▸
        sub_nonneg.mpr (hbound _ (hγ t (interior_subset ht)).2))
  have hb := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  dsimp only [f] at hb
  rw [hx,hy] at hb
  have ha : m*B*(primitive e r (D.time p y)-primitive e r (D.time p x)) ≤
      σ*(D.state p y-D.state p x) := by linarith
  rw [primitive_sub] at ha
  calc
    _ ≤ σ*(D.state p y-D.state p x) := by simpa [length,mul_assoc] using ha
    _ ≤ |D.state p y-D.state p x| := by simpa [abs_mul,hs] using le_abs_self (σ*(D.state p y-D.state p x))

/-- A common bin width gives strict slack for both the short
and the long rule. At weight zero the regulated full length
is bounded also on the long range. -/
theorem small_gains {b r L m δ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hL : 0 ≤ L) (hm : 0 < m)
    (h : m*b*charge r L < m*Real.exp (-r)*δ) :
    (L ≤ 1 → L*b < δ) ∧ (1 ≤ L → b < δ) ∧ (r = 0 → L*b < δ) := by
  have hk := mul_le_mul_of_nonneg_left (charge_bound hr hL) (mul_nonneg hm.le hb)
  have hn : min L 1*b < δ := by
    apply lt_of_mul_lt_mul_left (a := m*Real.exp (-r)) _ (mul_nonneg hm.le (Real.exp_pos _).le)
    nlinarith only [hk,h]
  refine ⟨fun hl => by simpa [min_eq_left hl] using hn,
    fun hl => by simpa [min_eq_right hl] using hn,fun he => ?_⟩
  simp only [he,charge,↓reduceIte,neg_zero,Real.exp_zero,mul_one] at h
  exact lt_of_mul_lt_mul_left (by linarith : m*(L*b) < m*δ) hm.le

end
end Hilbert16.Interior.Frame
