module

public import Hilbert16.Flags.Gaussian

@[expose] public section

/-! The triangular system for the prescribed real jets. -/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Flags.Gaussian
variable {m : ℕ}

abbrev Jets (m : ℕ) := Fin m → ℝ

def system (m : ℕ) : Jets m →ₗ[ℝ] Jets m where
  toFun a i := ∑ j, a j * (jet (i.val+1) (j.val+1) 0).re
  map_add' x y := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [mul_assoc,Finset.mul_sum]

theorem system_injective (m : ℕ) : Injective (system m) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro a ha
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun ha i
    change ∑ j, a j * (jet (i.val+1) (j.val+1) 0).re = 0 at he
    rw [Finset.sum_eq_single i] at he
    · rw [diagonal,Complex.natCast_re] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · simp [ih j h]
      simp [zero_above _ (Nat.succ_lt_succ h)]
    simp

def interpolation (m : ℕ) : Jets m ≃L[ℝ] Jets m :=
  (LinearEquiv.ofBijective (system m) ⟨system_injective m,
    LinearMap.surjective_of_injective (system_injective m)⟩).toContinuousLinearEquiv

def forcing (A c d : ℝ) (h : Jets m) (i : Fin m) :=
  h i / c^(i.val+1) - A * (d/c)^(i.val+1) * (jet (i.val+1) 0 0).re

def coeff (A c d : ℝ) (h : Jets m) := (interpolation m).symm (forcing A c d h)

theorem coeff_eq (A c d : ℝ) (h : Jets m) (hc : c ≠ 0) (i : Fin m) :
    A * d^(i.val+1) * (jet (i.val+1) 0 0).re +
      c^(i.val+1) * ∑ j, coeff A c d h j * (jet (i.val+1) (j.val+1) 0).re = h i := by
  have he := congrFun ((interpolation m).apply_symm_apply (forcing A c d h)) i
  change ∑ j, coeff A c d h j * (jet (i.val+1) (j.val+1) 0).re = forcing A c d h i at he
  rw [he,forcing,div_pow]
  field_simp
  ring

def size (m : ℕ) := ‖(fun i : Fin m => (jet (i.val+1) 0 0).re)‖ + 1

theorem size_ge (m : ℕ) : 1 ≤ size m := le_add_of_nonneg_left (norm_nonneg _)

theorem forcing_bound {A c d : ℝ} (hc : 1 ≤ c) (hd : d ∈ Icc 0 c) (h : Jets m) :
    ‖forcing A c d h‖ ≤ (‖h‖ / c + |A| * (d/c)) * size m := by
  have hp := zero_lt_one.trans_le hc
  have hdc : 0 ≤ d/c := div_nonneg hd.1 hp.le
  have hsmall : d/c ≤ 1 := (div_le_one hp).mpr hd.2
  have hs := size_ge m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : ‖(jet (i.val+1) 0 0).re‖ ≤ size m :=
    (norm_le_pi_norm (fun i : Fin m => (jet (i.val+1) 0 0).re) i).trans (le_add_of_nonneg_right zero_le_one)
  have hpow : (d/c)^(i.val+1) ≤ d/c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hdc (pow_le_one₀ hdc hsmall)
  have hpow' : c ≤ c^(i.val+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left hp.le (one_le_pow₀ hc)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hp.le _),
    Real.norm_of_nonneg (pow_nonneg hdc _),Real.norm_eq_abs A,add_mul]
  refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) he (norm_nonneg _) (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hs)
  exact div_le_div₀ (norm_nonneg _) (norm_le_pi_norm h i) hp hpow'

theorem coeff_bound (m : ℕ) : ∃ M ≥ 0, ∀ A c d : ℝ, 1 ≤ c → d ∈ Icc 0 c → ∀ h : Jets m,
    ‖coeff A c d h‖ ≤ M * (‖h‖ / c + |A| * (d/c)) := by
  let L := (interpolation m).symm.toContinuousLinearMap
  refine ⟨‖L‖ * size m,mul_nonneg (norm_nonneg _) (zero_le_one.trans (size_ge m)),?_⟩
  intro A c d hc hd h
  refine (L.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_left (forcing_bound hc hd h) (norm_nonneg _)).trans_eq (by ring)

end Hilbert16.Flags.Gaussian
