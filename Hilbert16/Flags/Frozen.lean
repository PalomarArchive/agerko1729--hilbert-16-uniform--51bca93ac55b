module

public import Hilbert16.Flags.Recipes
public import Hilbert16.Flags.CompareRoot

@[expose] public section

/-!
# Evaluation and comparison at the frozen monomial (Proposition 7.44)

Only the coefficients in the finite Taylor lists and the two
Jacobian matrices require bounds. The lower bound on the order
of the formal residual supplies its bound after evaluation.
-/

noncomputable section
namespace Hilbert16.Flags
open Exponent

variable {R T : Type*} [CommRing R] [CommRing T]

def Grade.slow (G : Grade T) (φ : R →+* T) : Subring R where
  carrier := {r | G.holds 0 (φ r)}
  zero_mem' := by simpa using G.zero 0
  one_mem' := by simpa using G.one
  add_mem' := by intro x y h₁ h₂; simpa using G.add h₁ h₂
  neg_mem' := by intro x h; simpa using G.neg h
  mul_mem' := by intro x y h₁ h₂; simpa using G.left h₁ h₂

namespace Spectrum
variable (S : Spectrum 1) {I : Type*} [Fintype I] [DecidableEq I]
variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T) (κ : ℝ)
variable (J : Matrix I I R) (B : I → List I → Series 1 R) (W : Finset (List I))

def value (x : Series 1 R) : T :=
  FiniteSeries.evaluate φ χ (FiniteSeries.cut (S.below κ) x)

theorem value_eq (x : Series 1 R) :
    S.value φ χ κ x = ∑ a ∈ S.below κ, φ (x.coeff a) * χ (.ofAdd a) :=
  FiniteSeries.evaluate_cut _ _ _ _

def model := Grade.polyValue (φ.mapMatrix J) W (fun i w => S.value φ χ κ (B i w))

def approximation (i : I) := S.value φ χ κ (S.implicitRoot J B i)

theorem model_eq (i : I) :
    S.model φ χ κ J B W (S.approximation φ χ κ J B) i =
      FiniteSeries.evaluate φ χ (S.surrogate J B κ W (S.implicitRoot J B) i) :=
  (S.evaluate_surrogate J B φ χ κ W (S.implicitRoot J B) i).symm

variable {φ χ κ J B W}

structure Bounds (G : Grade T) (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)
    (κ : ℝ) (J : Matrix I I R) (B : I → List I → Series 1 R) (W : Finset (List I)) : Prop where
  monomial : ∀ a, G.holds (head a) (χ (.ofAdd a))
  jacobian : ∀ i j, J i j ∈ G.slow φ
  inverse : ∀ i j, J⁻¹ i j ∈ G.slow φ
  coefficient : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ G.slow φ

variable {G : Grade T} (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
  (hb : S.Bounds G φ χ κ J B W)
include h hW hJ hb

theorem model_bound (i : I) :
    G.holds κ (S.model φ χ κ J B W (S.approximation φ χ κ J B) i) := by
  have hx := S.implicitRoot_mem (G.slow φ) J B h hW hb.inverse hb.coefficient
  rw [model_eq,FiniteSeries.evaluate_sum]
  apply G.sum
  intro a ha
  exact G.weaken (G.left (S.surrogate_mem _ J B hb.jacobian hb.coefficient hx i a)
    (hb.monomial a)) (S.surrogate_lower J B hJ h hW i ha)

omit h hW hJ in
theorem value_bound {x : Series 1 R} {b : ℝ}
    (hc : ∀ a ∈ S.below κ, x.coeff a ∈ G.slow φ)
    (hx : ∀ a ∈ S.below κ, x.coeff a ≠ 0 → b ≤ head a) : G.holds b (S.value φ χ κ x) := by
  rw [value_eq]
  apply G.sum
  intro a ha
  by_cases hz : x.coeff a = 0
  · simpa [hz] using G.zero b
  · exact G.weaken (G.left (hc a ha) (hb.monomial a)) (hx a ha hz)

omit h hW hJ hb in
theorem gap : ∃ δ > 0, ∀ a ∈ S.M, 0 < a → δ ≤ head a := by
  obtain ⟨δ,hδ,hd⟩ := S.tree.1.gap
  exact ⟨δ,hδ,fun a ha hp => hd _ (Set.mem_image_of_mem _ ha) (head_lt_head.mpr hp)⟩

omit h hW hJ in
theorem value_positive {x : Series 1 R} {b : ℝ}
    (hd : ∀ a ∈ S.M, 0 < a → b ≤ head a) (hx : x.Positive)
    (hc : ∀ a ∈ S.below κ, x.coeff a ∈ G.slow φ) : G.holds b (S.value φ χ κ x) :=
  S.value_bound hb hc fun a ha he => hd a (S.mem_below.mp ha).1 (hx.pos he)

omit hJ in
theorem approximation_bound {δ : ℝ} (hd : ∀ a ∈ S.M, 0 < a → δ ≤ head a) (i : I) :
    G.holds δ (S.approximation φ χ κ J B i) :=
  S.value_positive hb hd (S.implicitRoot_increment J B i).2
    (S.implicitRoot_mem _ J B h hW hb.inverse hb.coefficient i)

/-- The true displacement is tested in the *same* finite surrogate.
Its residual estimate is where the Taylor remainder and the
discarded conjugate derivatives enter. -/
theorem compare_frozen {x : I → T} {a b : ℝ} (hb' : 0 < b) (ha : a ≤ κ)
    (hx : ∀ i, G.holds b (x i)) (hr : ∀ i, G.holds a (S.model φ χ κ J B W x i)) :
    ∀ i, G.holds a (x i - S.approximation φ χ κ J B i) := by
  obtain ⟨δ,hδ,hd⟩ := S.gap
  have hJ' : φ.mapMatrix J⁻¹ * φ.mapMatrix J = 1 := by
    rw [← map_mul,Matrix.nonsing_inv_mul J hJ,map_one]
  refine G.compare _ _ W (fun i w => S.value φ χ κ (B i w)) (lt_min hb' hδ) hJ' hb.inverse
    ?_ ?_ (fun i => G.weaken (hx i) (min_le_left _ _))
    (fun i => G.weaken (S.approximation_bound h hW hb hd i) (min_le_right _ _))
    (fun i => G.sub (hr i) (G.weaken (S.model_bound h hW hJ hb i) ha))
  · intro i w hw
    refine S.value_bound hb (hb.coefficient i w hw) (fun a ha _ => ?_)
    exact le_of_not_gt fun hh => (S.nonneg (S.mem_below.mp ha).1).not_gt (head_lt_head.mp hh)
  · intro i j hw
    have hp := S.increment_of_zero (h.supports i [j]) (h.linear i j)
    exact G.weaken (S.value_positive hb hd hp.2 (hb.coefficient i [j] hw)) (min_le_right _ _)

end Spectrum
end Hilbert16.Flags
