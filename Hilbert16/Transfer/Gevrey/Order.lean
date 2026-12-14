module

public import Hilbert16.Transfer.Gevrey.Defect

@[expose] public section

/-! A cutoff at a fixed fraction of the inverse asymptotic
parameter. Its smoothing error and defect are exponentially
small in that inverse parameter. -/

noncomputable section

namespace Hilbert16.Transfer.Gevrey

open Set Filter Topology
open Real (smoothTransition)

open Complex CauchyGreen

variable {K C δ X : ℝ} {n m j : ℕ} {a : ℕ → ℂ}

def lower (δ X : ℝ) := ⌊δ*X/2⌋₊
def upper (δ X : ℝ) := ⌊δ*X⌋₊+1

structure Order (K δ X : ℝ) : Prop where
  pos : 0 < δ
  constant : 0 ≤ K
  small : K*δ ≤ 1/4
  large : 8 ≤ δ*X

namespace Order
variable (D : Order K δ X)
include D

lemma size : 0 < X := pos_of_mul_pos_right (by linarith [D.large]) D.pos.le
lemma nonneg : 0 ≤ K/X := div_nonneg D.constant D.size.le
lemma cutoff : 0 ≤ δ*X := by linarith [D.large]

lemma left : (lower δ X:ℝ) < δ*X := by
  have hh := Nat.floor_le (show 0 ≤ δ*X/2 by linarith [D.large])
  unfold lower
  linarith [D.large]

omit D in
lemma right (_D : Order K δ X) : δ*X < (upper δ X:ℝ) := by
  simpa [upper] using Nat.lt_floor_add_one (δ*X)

lemma ratio : K/X*(upper δ X:ℝ) ≤ 1/2 := by
  have h : (upper δ X:ℝ) ≤ 2*(δ*X) := by
    unfold upper
    push_cast
    linarith [Nat.floor_le D.cutoff,D.large]
  rw [div_mul_eq_mul_div,div_le_iff₀ D.size]
  linarith only [mul_le_mul_of_nonneg_left h D.constant,mul_le_mul_of_nonneg_right D.small D.size.le]

lemma exp : Real.exp (-(lower δ X:ℝ)/2) ≤ Real.exp (-(δ/8)*X) := by
  rw [Real.exp_le_exp]
  unfold lower
  linarith [Nat.lt_floor_add_one (δ*X/2),D.large]

lemma bounded (hC : 0 ≤ C) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a‖ ≤ 2*C :=
  norm_le hC D.nonneg D.cutoff D.right.le D.ratio ha

lemma fixed (hC : 0 ≤ C) (hm : (m:ℝ) ≤ δ*X) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a m‖ ≤ 2*major C K m / X^m := by
  refine (fixed_order hC D.nonneg hm D.right.le D.ratio (fun j _ h => ha j h)).trans_eq ?_
  unfold major
  rw [div_pow]
  ring

lemma optimal (hC : 0 ≤ C) (hj : lower δ X ≤ j) (hj' : j ≤ upper δ X)
    (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a j‖ ≤ 4*C*Real.exp (-(δ/8)*X) :=
  (frozen hC D.nonneg D.left.le D.right.le D.ratio hj hj' (fun k _ h => ha k h)).trans
    (mul_le_mul_of_nonneg_left D.exp (by positivity))

end Order

variable {H : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z : ℂ}

def radius (δ : ℝ) (H : ℂ → ℂ) (z : ℂ) := δ*Real.exp (H z).re

lemma radius_smooth (hH : AnalyticAt ℂ H z) (δ : ℝ) {N : ℕ∞} : ContDiffAt ℝ N (radius δ H) z :=
  contDiffAt_const.mul ((reCLM.contDiff.contDiffAt.comp z (hH.restrictScalars (𝕜 := ℝ)).contDiffAt).exp)

lemma radius_deriv (hH : AnalyticAt ℂ H z) (δ : ℝ) (w : ℂ) :
    fderiv ℝ (fun z => (radius δ H z:ℂ)) z w =
      (radius δ H z * (deriv H z * w).re : ℝ) := by
  have h := reCLM.hasFDerivAt.comp z (hH.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd := (ofRealCLM.hasFDerivAt.comp z (h.exp.const_mul δ)).fderiv
  change fderiv ℝ (fun z => (radius δ H z:ℂ)) z = _ at hd
  rw [hd]
  change ↑(δ*(Real.exp (H z).re * (fderiv ℂ H z w).re)) = (↑(radius δ H z * (deriv H z * w).re):ℂ)
  rw [fderiv_eq_deriv_mul,radius,mul_assoc]

lemma radius_bound (hd : 0 ≤ δ) (hH : AnalyticAt ℂ H z) :
    ‖dbar (fun z => (radius δ H z:ℂ)) z‖ ≤ radius δ H z * ‖deriv H z‖ := by
  have hv : 0 ≤ radius δ H z := mul_nonneg hd (Real.exp_pos _).le
  let V := fun z => (radius δ H z:ℂ)
  have hh (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ V z w‖ ≤ radius δ H z * ‖deriv H z‖ := by
    unfold V
    rw [radius_deriv hH,norm_real,norm_mul,Real.norm_of_nonneg hv,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hv
    simpa [hw] using abs_re_le_norm (deriv H z * w)
  have ht := norm_add_le (fderiv ℝ V z 1) (I * fderiv ℝ V z I)
  rw [norm_mul,norm_I,one_mul] at ht
  change ‖dbar V z‖ ≤ _
  unfold dbar
  rw [norm_div,norm_ofNat]
  linarith [hh _ norm_one,hh _ norm_I]

theorem optimal_defect : ∃ B ≥ (0:ℝ), ∀ {H : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C K δ : ℝ},
    AnalyticAt ℂ H z → Order K δ (Real.exp (H z).re) → 0 ≤ C →
    (∀ j < upper δ (Real.exp (H z).re), AnalyticAt ℂ (A j) z ∧ ‖A j z‖ ≤ major C (K/Real.exp (H z).re) j) →
    ‖dbar (realize (radius δ H) A) z‖ ≤ B*C*radius δ H z*‖deriv H z‖*Real.exp (-(δ/8)*Real.exp (H z).re) := by
  obtain ⟨B,hB,h⟩ := defect_bound
  refine ⟨B,hB,?_⟩
  intro H A z C K δ hH D hC ha
  refine (h (radius_smooth hH δ) D.left D.right hC D.nonneg D.ratio
    (fun j hj => (ha _ hj).1) (fun j _ hj => (ha _ hj).2)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (radius_bound D.pos.le hH) (mul_nonneg hB hC)
  rw [← mul_assoc] at hh
  exact mul_le_mul hh D.exp (Real.exp_pos _).le (le_trans (by positivity) hh)

end Hilbert16.Transfer.Gevrey

