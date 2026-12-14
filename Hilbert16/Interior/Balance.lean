module

public import Hilbert16.Interior.JetRetention

@[expose] public section

/-!
# Normalization at a comparable balance scale (§12.20, Step 7)

The leading coefficient is factored out. With the penultimate
coefficient zero, a balance is specified by upper bounds on all
lower coefficients and attainment by one coefficient.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def gap (i : Fin (m+1)) := m+2-i.val

structure Balance (a : Coeff m) (S : ℝ) : Prop where
  nonnegative : 0 ≤ S
  upper : ∀ i, ‖a i‖ ≤ S ^ gap i
  attained : ∃ i, ‖a i‖ = S ^ gap i

theorem gap_pos (i : Fin (m+1)) : 0 < gap i := by unfold gap; omega

theorem exists_balance (a : Coeff m) : ∃ S, Balance a S := by
  let r := fun i => ‖a i‖ ^ (gap i:ℝ)⁻¹
  have hr (i) : 0 ≤ r i := Real.rpow_nonneg (norm_nonneg _) _
  have he (i) : r i ^ gap i = ‖a i‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (gap_pos i).ne'
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨r j,hr j,fun i => ?_,j,(he j).symm⟩
  rw [← he i]
  exact pow_le_pow_left₀ (hr i) (hj _ (Finset.mem_univ i)) _

def scaled (a : Coeff m) (s : ℂ) : Coeff m := fun i => a i / s ^ gap i

def balanceSet (m : ℕ) (K : ℝ) := {a : Coeff m | (K^(m+2))⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ K^(m+2)}

theorem compact_balanceSet (m : ℕ) (K : ℝ) : IsCompact (balanceSet m K) := by
  apply (isCompact_closedBall (0 : Coeff m) (K^(m+2))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  exact fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem nonzero_balanceSet (m : ℕ) {K : ℝ} (hK : 1 ≤ K) : (0 : Coeff m) ∉ balanceSet m K :=
  fun h => (by positivity : 0 < (K^(m+2))⁻¹).not_ge (by simpa only [norm_zero] using h.1)

theorem Balance.compact_range {a : Coeff m} {S K : ℝ} {s : ℂ} (h : Balance a S)
    (hK : 1 ≤ K) (hs : s ≠ 0) (hu : S ≤ K*‖s‖) (hl : ‖s‖ ≤ K*S) :
    scaled a s ∈ balanceSet m K := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hb (i : Fin (m+1)) : K^gap i ≤ K^(m+2) := pow_le_pow_right₀ hK (Nat.sub_le ..)
  have he (i) : ‖scaled a s i‖ = ‖a i‖ / ‖s‖^gap i := by simp [scaled]
  constructor
  · obtain ⟨i,hi⟩ := h.attained
    refine le_trans ?_ (norm_le_pi_norm (scaled a s) i)
    rw [he,hi,le_div_iff₀ (pow_pos hpos _),inv_mul_le_iff₀ (by positivity : 0 < K^(m+2))]
    refine (pow_le_pow_left₀ hpos.le hl _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hb i) (pow_nonneg h.nonnegative _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [he,div_le_iff₀ (pow_pos hpos _)]
  refine ((h.upper i).trans (pow_le_pow_left₀ h.nonnegative hu _)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hb i) (by positivity)

theorem Balance.annulus {a : Coeff m} {S K H : ℝ} {s z : ℂ} (h : Balance a S)
    (hK : 1 ≤ K) (hH : 0 < H) (hs : S ≤ K*‖s‖) (hz : H*‖s‖ < ‖z‖) (i : Fin (m+1)) :
    ‖scaled a z i‖ ≤ (K/H)^gap i := by
  have hp : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz
  have he : S/‖z‖ ≤ K/H := (div_le_div_iff₀ hp hH).mpr (by
    calc
      S*H ≤ K*‖s‖*H := mul_le_mul_of_nonneg_right hs hH.le
      _ = K*(H*‖s‖) := by ring
      _ ≤ K*‖z‖ := mul_le_mul_of_nonneg_left hz.le (by linarith))
  simp only [scaled,norm_div,norm_pow]
  calc
    _ ≤ S^gap i / ‖z‖^gap i := div_le_div_of_nonneg_right (h.upper i) (by positivity)
    _ = (S/‖z‖)^gap i := (div_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (div_nonneg h.nonnegative hp.le) he _

theorem rescale_state {s : ℂ} (hs : s ≠ 0) (a : Coeff m) (z : ℂ) :
    state a (s*z) = s^(m+2) * state (scaled a s) z := by
  unfold state depressed poly
  rw [mul_pow,mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : s^gap i * s^i.val = s^(m+2) := by
    rw [← pow_add,show gap i + i.val = m+2 by unfold gap; omega]
  change a i*(s*z)^i.val = s^(m+2)*((a i/s^gap i)*z^i.val)
  rw [mul_pow,← he]
  field_simp

end Hilbert16.Interior.Scalar
