module

public import Hilbert16.Flags.Zone.Bounds

@[expose] public section

/-! Real logarithmic speed controls a whole complex neighbourhood of a
point in a buffered strip. The reciprocal speed is uniformly Lipschitz. -/

noncomputable section
open Function Filter Set Topology Asymptotics Metric
namespace Hilbert16.Flags
variable {B : ℝ} {F : ℝ → ℝ}

lemma PointRate.reciprocal {s : ℝ} (h : PointRate F s) :
    DifferentiableAt ℝ (deriv F)⁻¹ s ∧ ‖deriv (deriv F)⁻¹ s‖ ≤ 4 := by
  have hp : 0 < deriv F s := by linarith [h.large,h.lower]
  have ht := h.second.inv hp.ne'
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.deriv,norm_div,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (sq_pos_of_pos hp)]
  have ha := h.acceleration.trans (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ F s by linarith [h.large]) (show (9/8:ℝ) ≤ 2 by norm_num))
  rw [Real.rpow_two] at ha
  nlinarith [h.large,h.lower]

lemma PointRate.reciprocal_lip (h : ∀ u ≥ B,PointRate F u) {s t : ℝ} (hs : B ≤ s) (ht : B ≤ t) :
    |(deriv F t)⁻¹ - (deriv F s)⁻¹| ≤ 4*|t-s| :=
  (convex_Ici B).norm_image_sub_le_of_norm_deriv_le (fun _ h' => (h _ h').reciprocal.1)
    (fun _ h' => (h _ h').reciprocal.2) hs ht

lemma PointRate.double (h : ∀ u ≥ B,PointRate F u) {s t : ℝ}
    (hs : B ≤ s) (ht : B ≤ t) (he : |t-s| ≤ (deriv F s)⁻¹/8) : deriv F t ≤ 2*deriv F s := by
  have hp : 0 < deriv F s := by linarith [(h s hs).large,(h s hs).lower]
  have hq : 0 < deriv F t := by linarith [(h t ht).large,(h t ht).lower]
  have hu := neg_le_of_abs_le (PointRate.reciprocal_lip h hs ht)
  have hv : (2*deriv F s)⁻¹ ≤ (deriv F t)⁻¹ := by
    rw [mul_inv_rev]
    linarith
  exact (inv_le_inv₀ (mul_pos zero_lt_two hp) hq).mp hv

namespace Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {z w : ℂ}

lemma disc_strip (hh : ∀ u ≥ -(B+1),PointRate (L.realPath a b i) u)
    (hl : -B ≤ z.re) (hw : |z.im| * L.rate a b i z.re ≤ 2)
    (hd : w ∈ closedBall z ((L.rate a b i z.re)⁻¹/8)) :
    w ∈ L.angularStrip a b i (B+1) 6 ∧ L.rate a b i w.re ≤ 2*L.rate a b i z.re := by
  have hs : -(B+1) ≤ z.re := by linarith
  have hp : 1 ≤ L.rate a b i z.re := by
    change 1 ≤ deriv _ _
    linarith [(hh _ hs).lower,(hh _ hs).large]
  rw [mem_closedBall,dist_eq_norm] at hd
  have he := (Complex.abs_re_le_norm (w-z)).trans hd
  rw [Complex.sub_re] at he
  have ht : -(B+1) ≤ w.re := by linarith [neg_le_of_abs_le he,inv_le_one_of_one_le₀ hp]
  have hq : 0 < L.rate a b i w.re := by
    change 0 < deriv _ _
    linarith [(hh _ ht).lower,(hh _ ht).large]
  have hu : L.rate a b i w.re ≤ 2*L.rate a b i z.re := PointRate.double hh hs ht he
  refine ⟨⟨ht,(le_div_iff₀ hq).mpr ?_⟩,hu⟩
  have hx := (abs_sub_abs_le_abs_sub w.im z.im).trans ((Complex.abs_im_le_norm (w-z)).trans hd)
  have hy := mul_le_mul_of_nonneg_right hx (zero_le_one.trans hp)
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg w.im),
    inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hp))]

lemma disc_step {K : ℝ}
    (hh : ∀ u ≥ -(B+1),PointRate (L.realPath a b i) u)
    (hv : ∀ s ∈ L.angularStrip a b i (B+1) 6,
      Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) 1 K 1)
    (hl : -B ≤ z.re) (hw : |z.im| * L.rate a b i z.re ≤ 2)
    (hd : ‖w-z‖ * L.rate a b i z.re ≤ 1/8) :
    ‖L.path a b i w-L.path a b i z‖ ≤ 4*(L.rate a b i z.re * ‖w-z‖) := by
  let D := L.rate a b i z.re
  have hs : -(B+1) ≤ z.re := by linarith
  have hp : 0 < D := by change 0 < deriv _ _; linarith [(hh _ hs).large,(hh _ hs).lower]
  let W := closedBall z (D⁻¹/8)
  have hw' : w ∈ W := by
    unfold W
    rw [mem_closedBall,dist_eq_norm,show D⁻¹/8 = (1/8)/D by ring,le_div_iff₀ hp]
    exact hd
  have ha : ∀ v ∈ W,DifferentiableAt ℂ (L.path a b i) v ∧ ‖deriv (L.path a b i) v‖ ≤ 4*D := by
    intro v he
    obtain ⟨hu,hr⟩ := L.disc_strip hh hl hw he
    have hs := hv v hu
    refine ⟨hs.analytic.differentiableAt,?_⟩
    have hn := norm_sub_norm_le (deriv (L.path a b i) v) (L.rate a b i v.re:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ L.rate a b i v.re by linarith [hs.large,hs.speed])] at hn
    linarith [hs.derivative]
  rw [← mul_assoc]
  exact (convex_closedBall z (D⁻¹/8)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha x hx).1) (fun x hx => (ha x hx).2) (mem_closedBall_self (by positivity)) hw'

end Layout
end Hilbert16.Flags
