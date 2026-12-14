module

public import Hilbert16.Flags.FormalResidual
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section

/-!
# The finite surrogate as an exponential polynomial

The monoid algebra gives an evaluation map into any commutative
ring with a character of the exponent group. It evaluates only
finite expressions. Cancellation of the coefficients through a
prescribed order is proved in the formal array ring first.
-/

noncomputable section
namespace Hilbert16.Flags
open Exponent

abbrev FiniteSeries (n : ℕ) (R : Type*) [CommRing R] := AddMonoidAlgebra R (Exponent n)

namespace FiniteSeries
variable {n : ℕ} {R T : Type*} [CommRing R] [CommRing T]

def evaluate (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T) :
    FiniteSeries n R →+* T :=
  AddMonoidAlgebra.liftNCRingHom φ χ fun _ _ => Commute.all _ _

@[simp] theorem evaluate_single (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (a : Exponent n) (r : R) :
    evaluate φ χ (AddMonoidAlgebra.single a r) = φ r * χ (.ofAdd a) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

theorem evaluate_sum (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (p : FiniteSeries n R) :
    evaluate φ χ p = ∑ a ∈ p.coeff.support, φ (p.coeff a) * χ (.ofAdd a) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  simp only [Finsupp.sum,map_sum,evaluate_single]

def embedCoeff (n : ℕ) (R : Type*) [CommRing R] : R →+* Series n R where
  toFun := Series.single 0
  map_zero' := Series.ext fun _ => by simp
  map_one' := Series.single_zero_one
  map_add' r s := Series.ext fun a => by by_cases h : a = 0 <;> simp [h]
  map_mul' r s := by rw [Series.single_mul_single,zero_add]

def monomial (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Exponent n) →* Series n R where
  toFun a := Series.single a.toAdd 1
  map_one' := Series.single_zero_one
  map_mul' a b := by
    rw [Series.single_mul_single,mul_one]
    rfl

def toSeries (n : ℕ) (R : Type*) [CommRing R] : FiniteSeries n R →+* Series n R :=
  evaluate (embedCoeff n R) (monomial n R)

@[simp] theorem toSeries_single (a : Exponent n) (r : R) :
    toSeries n R (AddMonoidAlgebra.single a r) = Series.single a r := by
  rw [toSeries,evaluate_single]
  change Series.single 0 r * Series.single a 1 = _
  rw [Series.single_mul_single,zero_add,mul_one]

theorem coeff_toSeries (p : FiniteSeries n R) (a : Exponent n) :
    (toSeries n R p).coeff a = p.coeff a := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single b r => by_cases h : a = b <;> simp [h]

theorem toSeries_injective : Function.Injective (toSeries n R) := by
  intro x y h
  ext a
  simpa only [coeff_toSeries] using congrArg (fun x : Series n R => x.coeff a) h

def cut (U : Finset (Exponent n)) (x : Series n R) : FiniteSeries n R :=
  ∑ a ∈ U, AddMonoidAlgebra.single a (x.coeff a)

@[simp] theorem toSeries_cut (U : Finset (Exponent n)) (x : Series n R) :
    toSeries n R (cut U x) = Series.clip U x := by
  simp [cut,Series.clip,map_sum]

theorem evaluate_cut (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (U : Finset (Exponent n)) (x : Series n R) :
    evaluate φ χ (cut U x) = ∑ a ∈ U, φ (x.coeff a) * χ (.ofAdd a) := by
  simp only [cut,map_sum,evaluate_single]

end FiniteSeries

namespace Spectrum
open FiniteSeries
variable {I R : Type*} [CommRing R] [Fintype I] (S : Spectrum 1)
variable (J : Matrix I I R) (B : I → List I → Series 1 R)

def surrogate (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) : FiniteSeries 1 R :=
  let d := fun j => cut (S.below κ) (X j)
  (∑ j, AddMonoidAlgebra.single 0 (J i j) * d j) +
    ∑ w ∈ W, cut (S.below κ) (B i w) * (w.map d).prod

theorem toSeries_surrogate (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) :
    toSeries 1 R (S.surrogate J B κ W X i) = S.residual J B κ W X i := by
  simp only [surrogate,map_add,map_sum,map_mul,toSeries_single,toSeries_cut,map_list_prod,
    List.map_map,Function.comp_def,residual,mix,polynomial,term_eq,truncate]

theorem surrogate_lower [DecidableEq I] (hJ : IsUnit J.det) (h : S.Regular B)
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : a ∈ (S.surrogate J B κ W (S.implicitRoot J B) i).coeff.support) :
    κ ≤ head a := by
  by_contra! he
  apply Finsupp.mem_support_iff.mp ha
  rw [← coeff_toSeries,toSeries_surrogate,S.implicitRoot_residual J B hJ h hW i he]

theorem evaluate_surrogate {T : Type*} [CommRing T] (φ : R →+* T)
    (χ : Multiplicative (Exponent 1) →* T) (κ : ℝ) (W : Finset (List I))
    (X : I → Series 1 R) (i : I) :
    let D := fun x => FiniteSeries.evaluate φ χ (cut (S.below κ) x)
    FiniteSeries.evaluate φ χ (S.surrogate J B κ W X i) =
      (∑ j, φ (J i j) * D (X j)) + ∑ w ∈ W, D (B i w) * (w.map (fun j => D (X j))).prod := by
  simp [surrogate,map_sum,map_list_prod,List.map_map,Function.comp_def]

end Spectrum
end Hilbert16.Flags
