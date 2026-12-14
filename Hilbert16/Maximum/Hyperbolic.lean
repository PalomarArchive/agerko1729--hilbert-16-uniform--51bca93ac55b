module

public import Hilbert16.Maximum.Bounded
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Harmonic barriers on bounded windows

The coordinate includes the translation and the factor κ.
Its real and imaginary parts need not be Euclidean coordinates
on the window. The hypotheses concern only their ranges.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Hilbert16.Maximum

theorem sinh_re (z : ℂ) : (sinh z).re = Real.sinh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z,sinh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_re,mul_im,← ofReal_cosh,← ofReal_sinh,← ofReal_sin,← ofReal_cos]

theorem cosh_re (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_re,mul_im,← ofReal_cosh,← ofReal_sinh,← ofReal_sin,← ofReal_cos]

theorem cos_lower {y a : ℝ} (hy : |y| ≤ a) (ha : a ≤ Real.pi) :
    Real.cos a ≤ Real.cos y := by
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha hy

theorem sinh_sides (z : ℂ) (h : z.re = 0 ∨ |z.im| = Real.pi/2) : (sinh z).re = 0 := by
  rw [sinh_re]
  rcases h with h | h
  · simp [h]
  · rw [← Real.cos_abs z.im,h,Real.cos_pi_div_two,mul_zero]

theorem sinh_upper {z : ℂ} (hz : 0 ≤ z.re) : (sinh z).re ≤ Real.exp z.re := by
  rw [sinh_re]
  have hu := mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr hz) (Real.cos_le_one z.im)
  linarith [Real.cosh_pos z.re,Real.cosh_add_sinh z.re]

theorem sinh_lower {z : ℂ} {x y : ℝ} (hx : 0 < x) (hx' : x ≤ z.re)
    (hy : |z.im| ≤ y) (hy' : y < Real.pi/2) :
    0 < Real.sinh x * Real.cos y ∧ Real.sinh x * Real.cos y ≤ (sinh z).re := by
  have hs := Real.sinh_pos_iff.mpr hx
  have hc : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,abs_nonneg z.im],hy'⟩
  refine ⟨mul_pos hs hc,?_⟩
  rw [sinh_re]
  exact mul_le_mul (Real.sinh_le_sinh.mpr hx') (cos_lower hy (by linarith [Real.pi_pos]))
    hc.le (Real.sinh_nonneg_iff.mpr (hx.le.trans hx'))

variable {ψ G : ℂ → ℂ} {Ω : Set ℂ} {B t k R a : ℝ}

def sinhWeight (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := t * sinh (ψ z)

theorem hol_sinhWeight (h : DiffContOnCl ℂ ψ Ω) (t : ℝ) :
    DiffContOnCl ℂ (sinhWeight t ψ) Ω :=
  ⟨h.differentiableOn.csinh.const_mul _,
    continuousOn_const.mul (continuous_sinh.comp_continuousOn h.continuousOn)⟩

@[simp] theorem sinhWeight_re (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    (sinhWeight t ψ z).re = t * (sinh (ψ z)).re := by simp [sinhWeight,mul_re]

/-- The cost comparison in §6.16, Step 3. L and l are the
logarithms of the two positive slopes. -/
theorem sinh_cost {u : ℂ} {X x L l C E : ℝ} (ht : 0 ≤ t)
    (hl : l-L ≤ (1-k)*(x-X)+C) (hu : 0 ≤ u.re) (he : u.re ≤ k*(x-X)+E) :
    t * Real.exp (X-L) * (sinh u).re ≤ t * Real.exp (C+E) * Real.exp (x-l) := by
  apply le_trans (mul_le_mul_of_nonneg_left (sinh_upper hu) (mul_nonneg ht (Real.exp_pos _).le))
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht

/-- Far end of the tube. The extra unit of exponent absorbs any
fixed logarithmic loss. -/
theorem far_end {d k C E X : ℝ} (hk : k < d) (hX : C+E ≤ X) :
    let B := (2-k)/(d-k)
    Real.exp (C+X+k*(B-1)*X) ≤ Real.exp (d*B*X-E) := by
  let B := (2-k)/(d-k)
  have hb : B * (d-k) = 2-k := div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
  have h : B * (d-k) * X = (2-k) * X := congrArg (· * X) hb
  change Real.exp (C+X+k*(B-1)*X) ≤ Real.exp (d*B*X-E)
  exact Real.exp_le_exp.mpr (by linarith)

def coshWeight (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := t * cosh (ψ z)

theorem hol_coshWeight (h : DiffContOnCl ℂ ψ Ω) (t : ℝ) :
    DiffContOnCl ℂ (coshWeight t ψ) Ω :=
  ⟨h.differentiableOn.ccosh.const_mul _,
    continuousOn_const.mul (continuous_cosh.comp_continuousOn h.continuousOn)⟩

@[simp] theorem coshWeight_re (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    (coshWeight t ψ z).re = t * (Real.cosh (ψ z).re * Real.cos (ψ z).im) := by
  simp [coshWeight,mul_re,cosh_re]

/-- Lemma 6.10, Step 5. The extra loss at the two ends of a
window contributes only a cosh ratio in the interior. -/
theorem window (hb : Bornology.IsBounded Ω) (hf : DiffContOnCl ℂ G Ω)
    (hψ : DiffContOnCl ℂ ψ Ω) (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < Real.pi/2)
    (hw : ∀ z ∈ frontier Ω, |(ψ z).im| ≤ a)
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp B ∨
      (|(ψ z).re| = R ∧ ‖G z‖ ≤ Real.exp (B+t)))
    {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ Real.exp (B + t / (Real.cosh R * Real.cos a) * Real.cosh (ψ z).re) := by
  let q := t / (Real.cosh R * Real.cos a)
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  have hp : 0 < Real.cosh R * Real.cos a := mul_pos (Real.cosh_pos _) hc
  have hq : 0 ≤ q := div_nonneg ht hp.le
  have hu (u : ℂ) (hu : u ∈ frontier Ω) :
      ‖G u‖ ≤ Real.exp B * Real.exp (-(coshWeight (-q) ψ u).re) := by
    rw [coshWeight_re,neg_mul,neg_neg,← Real.exp_add]
    have hy := cos_lower (hw u hu) (by linarith [Real.pi_pos])
    rcases h u hu with hf | ⟨he,hf⟩
    · exact hf.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg hq (mul_nonneg (Real.cosh_pos _).le (hc.le.trans hy)))))
    rw [← Real.cosh_abs,he]
    have he' : q * (Real.cosh R * Real.cos a) = t := div_mul_cancel₀ _ hp.ne'
    apply hf.trans
    rw [Real.exp_le_exp, ← he']
    gcongr
  have hh := bounded_weight hb (hol_coshWeight hψ (-q)) hf hu hz
  rw [coshWeight_re,neg_mul,neg_neg,← Real.exp_add] at hh
  refine hh.trans (Real.exp_le_exp.mpr (add_le_add_right ?_ B))
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Real.cosh_pos _).le (Real.cos_le_one _)) hq

theorem window_bounded {D C : ℝ} (hD : 0 ≤ D) (hC : 1 ≤ C) :
    D / Real.cosh (C * Real.log (2+D)) ≤ 2 := by
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  have h : 2+D ≤ Real.exp (C * Real.log (2+D)) := by
    apply (Real.log_le_iff_le_exp (by linarith)).mp
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hC
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(C * Real.log (2+D)))]

end Hilbert16.Maximum
