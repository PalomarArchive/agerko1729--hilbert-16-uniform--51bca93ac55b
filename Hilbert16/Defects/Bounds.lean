module

public import Hilbert16.Defects.Rate

@[expose] public section

/-! Quantitative estimates common to the three types of cutoff defect. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma poly_exp (C : ℝ) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * x ^ N ≤ Real.exp (a * x) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop N a ha).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hx'
  rw [Real.rpow_natCast] at hx
  exact (le_div_iff₀ (by positivity)).mp hx

lemma rpow_major (C : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hx'
  rw [Real.rpow_sub hx'] at hx
  exact (le_div_iff₀ (by positivity)).mp hx

def middle (X : ℝ) := X ^ (3 / 2 : ℝ)
def major (X : ℝ) := X ^ (5 / 4 : ℝ)
def force (F : ℝ) := F ^ (5 / 6 : ℝ)

lemma major_lower {X : ℝ} (hx : 1 ≤ X) : X ≤ major X := by
  exact Real.self_le_rpow_of_one_le hx (by norm_num)

lemma major_force {X F : ℝ} (hx : 0 ≤ X) (hf : middle X ≤ F) : major X ≤ force F := by
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hf (by norm_num : (0 : ℝ) ≤ 5 / 6)
  rw [← Real.rpow_mul hx] at he
  simpa only [major, force, show (3 / 2 : ℝ) * (5 / 6) = 5 / 4 by norm_num] using he

/-- A quadratic vertical remainder is bounded in the small range. -/
lemma taylor_small {X F t K : ℝ} (hx : 1 ≤ X) (hf : 0 ≤ F) (hK : 0 ≤ K)
    (ht : |t| * X ≤ K) (h : F ≤ middle X) :
    K * F ^ (9 / 8 : ℝ) * t ^ 2 ≤ K ^ 3 := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hpow : F ^ (9 / 8 : ℝ) ≤ X ^ 2 := by
    refine (Real.rpow_le_rpow hf h (by norm_num)).trans ?_
    rw [middle, ← Real.rpow_mul hX.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ ≤ K * X ^ 2 * t ^ 2 := by gcongr
    _ = K * (|t| * X) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ K * K ^ 2 := by gcongr
    _ = _ := by ring

/-- Polynomial cosine loss is negligible on the logarithmic scale. -/
lemma eventual_loss (K : ℝ) (N : ℕ) : ∀ᶠ F : ℝ in atTop,
    Real.log K + (N : ℝ) * Real.log F ≤ force F ∧ K ^ 3 + force F ≤ F / 2 := by
  have h₁ := rpow_major (4 * N) (by norm_num : (1 / 2 : ℝ) < 5 / 6)
  have h₂ := rpow_major 4 (by norm_num : (5 / 6 : ℝ) < 1)
  filter_upwards [h₁, h₂, eventually_ge_atTop (4 * K ^ 3), eventually_ge_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).eventually_ge_atTop (2 * Real.log K)]
    with F h₁ h₂ h₃ hF h₄
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hF (by norm_num : (0 : ℝ) < 1 / 2))
    (Nat.cast_nonneg (α := ℝ) N)
  rw [Real.rpow_one] at h₂
  unfold force
  constructor <;> linarith

/-- The middle and last ranges of §5.12 can be combined when the inverse
leading cosine is bounded by a polynomial in h = fσ. -/
lemma eventual_force {K : ℝ} (hK : 1 ≤ K) (N : ℕ) :
    ∀ᶠ F : ℝ in atTop, ∀ h R : ℝ, 1 ≤ h → F ≤ K * Real.exp h → Real.exp h ≤ K * F →
      Real.exp h ≤ K ^ 2 * h ^ N * R → 8 * force F ≤ R ∧ h ≤ force F := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨a, ha⟩ := eventually_atTop.mp (poly_exp (8 * K ^ 3) N (by norm_num : (0 : ℝ) < 1 / 6))
  filter_upwards [eventually_ge_atTop (K * Real.exp a), eventual_loss K 1] with F hF hlog
  intro h R hh hupper hlower hR
  have hF' : 0 < F := (mul_pos hK' (Real.exp_pos _)).trans_le hF
  have hx : a ≤ h := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hK').mp (hF.trans hupper))
  have he : force F ≤ K * Real.exp (h * (5 / 6)) := by
    unfold force
    refine (Real.rpow_le_rpow hF'.le hupper (by norm_num)).trans ?_
    rw [Real.mul_rpow hK'.le (Real.exp_pos _).le, ← Real.exp_mul]
    gcongr
    exact Real.rpow_le_self_of_one_le hK (by norm_num)
  constructor
  · apply (mul_le_mul_iff_right₀ (by positivity : 0 < K ^ 2 * h ^ N)).mp
    calc
      _ ≤ K ^ 2 * h ^ N * (8 * (K * Real.exp (h * (5 / 6)))) := by gcongr
      _ = (8 * K ^ 3 * h ^ N) * Real.exp (h * (5 / 6)) := by ring
      _ ≤ Real.exp ((1 / 6) * h) * Real.exp (h * (5 / 6)) :=
        mul_le_mul_of_nonneg_right (ha h hx) (Real.exp_pos _).le
      _ = Real.exp h := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hR
  · have he := Real.log_le_log (Real.exp_pos _) hlower
    rw [Real.log_exp, Real.log_mul hK'.ne' hF'.ne'] at he
    exact he.trans (by simpa using hlog.1)

lemma eventual_speed {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ x : ℝ in atTop, ∀ y, 0 ≤ y → y ≤ 2 * x → 2 * R * y ^ (9 / 8 : ℝ) ≤ major x := by
  filter_upwards [rpow_major (2 * R * (2 : ℝ) ^ (9 / 8 : ℝ))
    (by norm_num : (9 / 8 : ℝ) < 5 / 4), eventually_ge_atTop (0 : ℝ)] with x hx hx'
  intro y hy h
  calc
    _ ≤ 2 * R * (2 * x) ^ (9 / 8 : ℝ) := by gcongr
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) hx', ← mul_assoc]; exact hx

lemma square_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
  have h := Real.add_one_le_exp (t / 4)
  have he : Real.exp (t / 2) = Real.exp (t / 4) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith

lemma Rate.exp_weight {S : Set ℝ} (g : Rate S) {u : ℝ} (hu : u ∈ S) :
    Real.exp (g.val u / 2) ≤ 16 * g.weight u := by
  rw [Rate.weight, ← mul_div_assoc, le_div_iff₀ (g.speed_pos hu)]
  calc
    _ ≤ Real.exp (g.val u / 2) * (16 * Real.exp (g.val u / 2)) :=
      mul_le_mul_of_nonneg_left ((g.upper_sq hu).trans (square_exp (g.pos hu).le)) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add, add_halves]

end Hilbert16.Defects
