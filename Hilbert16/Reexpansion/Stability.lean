module

public import Hilbert16.Reexpansion.Shift
public import Hilbert16.Reexpansion.Condition

@[expose] public section

/-!
# Perturbing inverse Jacobians (§§8.5, 8.26)

Only the reference inverse is assumed to have power growth.
Multiplication by the reference inverse preserves arbitrarily
high accuracy. The resulting residual has norm at most one
half on the same filter.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type*} {l : Filter ι} {D : Floor l}
variable {R : Type} [NormedRing R] [CompleteSpace R]

theorem stable_inverse {a b : R} (h : IsUnit a) (he : ‖Ring.inverse a * (a-b)‖ ≤ 1/2) :
    IsUnit b ∧ ‖Ring.inverse b‖ ≤ 2 * ‖Ring.inverse a‖ := by
  have hu : IsUnit (1 - Ring.inverse a * (a-b)) :=
    isUnit_one_sub_of_norm_lt_one (he.trans_lt (by norm_num))
  have hv : IsUnit b := by
    have hw := h.mul hu
    rwa [mul_sub,mul_one,← mul_assoc,Ring.mul_inverse_cancel _ h,one_mul,sub_sub_self] at hw
  have hp := (norm_mul_le (Ring.inverse a * (a-b)) (Ring.inverse b)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [mul_sub,Ring.inverse_mul_cancel _ h,sub_mul,one_mul,mul_assoc,
    Ring.mul_inverse_cancel _ hv,mul_one] at hp
  exact ⟨hv,by linarith [norm_sub_norm_le (Ring.inverse b) (Ring.inverse a)]⟩

theorem Compared.stability {u v : ι → R} (h : Compared D u v)
    (hu : ∀ᶠ i in l, IsUnit (u i)) (hr : D.Moderate (Ring.inverse ∘ u)) :
    (∀ᶠ i in l, IsUnit (v i)) ∧ Compared D (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (u i - v i)
  have ht : D.Negligible t := h.error.product hr (Eventually.of_forall fun _ =>
    (norm_mul_le _ _).trans_eq (mul_comm _ _))
  have ht₀ : Tendsto t l (𝓝 0) := squeeze_zero_norm' (by simpa only [pow_one] using ht 1) D.zero
  have hz := ht₀.norm.eventually (eventually_le_nhds (by simp : ‖(0:R)‖ < 1/2))
  have hi := (hu.and hz).mono fun i hi => stable_inverse hi.1 hi.2
  have hv := hi.mono fun _ h => h.1
  refine ⟨hv,h.inverse hu hv hr ?_⟩
  apply (hr.norm.add hr.norm).of_le
  filter_upwards [hi] with i hi
  change ‖Ring.inverse (v i)‖ ≤ |‖Ring.inverse (u i)‖ + ‖Ring.inverse (u i)‖|
  rw [← two_mul]
  exact hi.2.trans (le_abs_self _)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Jets.stability [NormedAlgebra ℝ R] {x y : ι → X} {k : ℕ} {f g : ι → X → R}
    (h : Jets D x y k f g) (hu : ∀ᶠ i in l, IsUnit (f i (x i)))
    (hr : D.Moderate (Ring.inverse ∘ read f x)) :
    (∀ᶠ i in l, IsUnit (g i (y i))) ∧
      Jets D x y k (fun i => Ring.inverse ∘ f i) (fun i => Ring.inverse ∘ g i) := by
  obtain ⟨hv,hi⟩ := h.value.stability hu hr
  exact ⟨hv,h.inverse hu hv hr hi.right⟩

end Hilbert16.Reexpansion
