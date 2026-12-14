module

public import Hilbert16.Transfer.Sector.Segment

@[expose] public section

/-! A convex lateral sector admitting both directions of
exponential decay. The height increases in either direction. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}


structure Plane where
  σ : ℝ
  sign : |σ| = 1
  size : ℝ
  large : 1 ≤ size

namespace Plane
variable (P : Plane)

def R (z : ℂ) := z.re + P.σ*z.im
def region := {z : ℂ | P.size < P.R z ∧ ‖z‖ < 4*P.R z}
def direction (a : ℝ) : ℂ := ⟨-1/a,P.σ*(2/|a|)⟩

lemma square : P.σ*P.σ=1 := by nlinarith [sq_abs P.σ,P.sign]
lemma continuousR : Continuous P.R := Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)
lemma isOpen : IsOpen P.region := (isOpen_lt continuous_const P.continuousR).inter
  (isOpen_lt continuous_norm (continuous_const.mul P.continuousR))
@[simp] lemma R_add (w z : ℂ) : P.R (w+z)=P.R w+P.R z := by simp [R]; ring
@[simp] lemma R_scale (w : ℂ) (t : ℝ) : P.R (w*t)=P.R w*t := by simp [R]; ring
@[simp] lemma R_path (z v : ℂ) (t : ℝ) : P.R (path z v t) = P.R z + P.R v*t := by simp [path]

lemma sizeR (z : ℂ) : P.R z ≤ 2*‖z‖ := by
  have hh := le_abs_self (P.σ*z.im)
  rw [abs_mul,P.sign,one_mul] at hh
  unfold R
  linarith [Complex.re_le_norm z,Complex.abs_im_le_norm z]

lemma big (h : z ∈ P.region) : 1 ≤ P.R z := P.large.trans h.1.le

lemma slit (h : z ∈ P.region) : z ∈ Complex.slitPlane := by
  rcases eq_or_ne z.im 0 with he|he
  · exact Or.inl (by simpa [R,he] using zero_lt_one.trans_le (P.big h))
  exact Or.inr he

lemma nz (h : z ∈ P.region) : z ≠ 0 := by
  intro he; have hh := P.big h; rw [he] at hh; norm_num [R] at hh

lemma scale (h : z ∈ P.region) (ht : 1 ≤ t) : z*t ∈ P.region := by
  rw [region,mem_ofPred_eq,R_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans ht)]
  exact ⟨h.1.trans_le (le_mul_of_one_le_right (zero_le_one.trans (P.big h)) ht),
    by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h.2 (zero_lt_one.trans_le ht)⟩

lemma dir_bound (a : ℝ) : ‖P.direction a‖ ≤ 3/|a| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  simp only [direction,abs_div,abs_neg,abs_one,abs_mul,P.sign,abs_abs,one_mul]
  norm_num
  ring

lemma dir_R (a : ℝ) : 1/|a| ≤ P.R (P.direction a) ∧ P.R (P.direction a) ≤ 3/|a| := by
  unfold R direction
  simp only [← mul_assoc,P.square,one_mul]
  have h := (abs_le.mp (le_rfl : |-1/a| ≤ |-1/a|))
  simp only [abs_div,abs_neg,abs_one] at h
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith [h.1,h.2]

theorem move (h : z ∈ P.region) (a : ℝ) (ht : 0 ≤ t) : path z (P.direction a) t ∈ P.region := by
  have hd := P.dir_R a
  have hu : 0 ≤ 1/|a| := by positivity
  have hv : ‖P.direction a‖ ≤ 4*P.R (P.direction a) := by
    have hw := P.dir_bound a
    simp only [div_eq_mul_inv] at hw hd hu
    linarith [hd.1]
  refine ⟨?_,?_⟩
  · rw [R_path]
    exact h.1.trans_le (le_add_of_nonneg_right (mul_nonneg (hu.trans hd.1) ht))
  rw [R_path,mul_add,← mul_assoc]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h.2 ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right hv ht

end Plane
end Hilbert16.Transfer.Sector

