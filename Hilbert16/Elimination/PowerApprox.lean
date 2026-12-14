module

public import Hilbert16.Elimination.ProductLift
public import Hilbert16.Elimination.Moderate

@[expose] public section

/-!
# Finite accuracy for Newton calibration (§§8.3, 8.6–8.7)

All exponents below are integers. Spending one extra power
absorbs fixed constants. The radius exponent depends only on
the reference map. The hit accuracy is then chosen to meet
any prescribed bound for the correction.
-/

noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Elimination

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {x p : E} {A : E →L[ℝ] E} {r : ℝ} {N b c : ℕ}

theorem newton_nat (hr : 0 < r) (hr' : r ≤ 1/4) (hb : b+c+1 ≤ N)
    (hi : Injective A) (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E)
    (hA : ‖A‖ * r^c ≤ 1)
    (hf : ∀ y ∈ closedBall x (r^N), ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ * r^b ≤ 1)
    (hg : ∀ y ∈ closedBall x (r^N), DifferentiableAt ℝ g y ∧
      ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^(c+1)) : Newton g A x (r^N) := by
  have hh := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) hb
  refine newton_of_perturbation (B := 1 / r^b) (pow_pos hr N) hi hinv
    ((le_div_iff₀ (pow_pos hr c)).mpr hA) (by positivity)
    (fun y hy => ⟨(hf y hy).1,(le_div_iff₀ (pow_pos hr b)).mpr (hf y hy).2⟩) hg ?_
  calc
    _ ≤ 1/r^c * (1/r^b*r^(b+c+1) + r^(c+1)) := by gcongr
    _ = 2*r := by rw [pow_succ,pow_add,pow_succ]; field_simp; ring
    _ ≤ _ := by linarith

theorem inverse_error_nat (hr : 0 < r) (hr' : r ≤ 1/4) (hA : ‖A‖ * r^c ≤ 1)
    (hd : ‖p‖ ≤ r^(c+N+1)) : ‖A p‖ < r^N/2 := by
  calc
    _ ≤ ‖A‖ * ‖p‖ := A.le_opNorm _
    _ ≤ ‖A‖ * r^(c+N+1) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = (‖A‖ * r^c) * (r^N*r) := by rw [pow_succ,pow_add]; ring
    _ ≤ r^N*r := mul_le_of_le_one_left (by positivity) hA
    _ < _ := by rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr _)

end

namespace Box.Axis
variable {B D : Box} {F : B.Scalar} {U : B.Axis} {m : ℕ} {C : U.Contacts F m}

/-- Numerical bounds on the *reference* model. The inverse
may depend on the anchor. -/
structure InverseData (C : U.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × U.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  reference : ℕ → D.X × D.Y → D.X × D.Y
  inverse : ℕ → (D.X × D.Y) →L[ℝ] (D.X × D.Y)
  floor : Floor (atTop : Filter ℕ)
  a : ℕ
  b : ℕ
  c : ℕ
  linear : ∀ᶠ i in atTop, Injective (inverse i) ∧
    (inverse i).comp (fderiv ℝ (reference i) (D.atHit i)) = ContinuousLinearMap.id ℝ _ ∧
    ‖inverse i‖ * floor.r i ^ c ≤ 1
  smooth : ∀ᶠ i in atTop, ∀ q ∈ closedBall (D.atHit i) (floor.r i ^ a),
    ContDiffAt ℝ 2 (reference i) q ∧ ‖iteratedFDeriv ℝ 2 (reference i) q‖ * floor.r i ^ b ≤ 1

namespace InverseData
variable (I : InverseData C D)

def N := I.a + I.b + I.c + 1
def radius (i : ℕ) := I.floor.r i ^ I.N
def goal (i : ℕ) := I.J (U.rest.atHit (I.σ i),U.w F m (I.σ i))
def accuracy (P : ℕ) := I.c + max I.N P + 1

theorem tiny : ∀ᶠ i in atTop, 0 < I.floor.r i ∧ I.floor.r i ≤ 1/4 :=
  I.floor.pos.and (I.floor.zero.eventually (eventually_le_nhds (by norm_num)))

/-- A single forward map and width after the depth is fixed. -/
structure Perturbation (P : ℕ) where
  forward : D.X × D.Y → (B.X × U.E) × ℝ
  width : D.Scalar
  error : ∀ᶠ i in atTop, ‖I.goal i - I.J (forward (D.atHit i))‖ ≤ I.floor.r i ^ I.accuracy P
  derivatives : ∀ᶠ i in atTop, ∀ q ∈ closedBall (D.atHit i) (I.radius i),
    DifferentiableAt ℝ (I.J ∘ forward) q ∧
    ‖fderiv ℝ (I.J ∘ forward) q - fderiv ℝ (I.reference i) q‖ ≤ I.floor.r i ^ (I.c+1)
  unit : ∀ᶠ i in atTop, ∀ q ∈ Metric.ball (D.atHit i) (I.radius i), width q ≠ 0

namespace Perturbation
variable {I} {P : ℕ} (M : I.Perturbation P)

theorem cost {n : ℕ} (h : n ≤ max I.N P) : ∀ᶠ i in atTop,
    ‖I.inverse i (I.goal i - I.J (M.forward (D.atHit i)))‖ < I.floor.r i ^ n / 2 := by
  filter_upwards [I.linear,M.error,I.tiny] with i hi he hr
  refine inverse_error_nat hr.1 hr.2 hi.2.2 (he.trans ?_)
  apply pow_le_pow_of_le_one hr.1.le (by linarith [hr.2])
  unfold accuracy
  omega

def approximate : Approximate C D where
  σ := I.σ
  inc := I.inc
  J := I.J
  forward := M.forward
  width := M.width
  radius := I.radius
  inverse := I.inverse
  small := by
    have hh := I.floor.zero.pow I.N
    rw [zero_pow (by unfold N; omega)] at hh
    exact hh
  ball := by
    filter_upwards [I.tiny,I.linear,I.smooth,M.derivatives] with i hr hi hs hd
    have hh : I.radius i ≤ I.floor.r i ^ I.a :=
      pow_le_pow_of_le_one hr.1.le (by linarith [hr.2]) (by unfold N; omega)
    exact newton_nat (N := I.N) hr.1 hr.2 (by unfold N; omega) hi.1 hi.2.1 hi.2.2
      (fun q hq => hs q (closedBall_subset_closedBall hh hq)) hd
  defect := M.cost (le_max_left _ _)
  unit := M.unit

theorem displacement {H : Correction D} (hc : M.approximate.Calibrates H) :
    ∀ᶠ i in atTop, dist (H.q i) (D.atHit i) < I.floor.r i ^ P := by
  filter_upwards [hc,M.cost (le_max_right _ _)] with i hi hc
  exact hi.2.2.trans_lt (by change M.approximate.cost i < _ at hc; linarith)

end Perturbation
end InverseData
end Box.Axis
end Hilbert16.Elimination
