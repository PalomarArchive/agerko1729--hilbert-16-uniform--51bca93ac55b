module

public import Hilbert16.Flags.ScalarTree

@[expose] public section

/-! A single output tree attaches to an entire family of
tests. Its scale coordinate is the actual parent scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)

variable {ι A : Type}
def pullAt (x : ι → A) : (A → ℂ) →+* (ι → ℂ) where
  toFun f := f ∘ x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem weighted_eq (Z : ι → ℂ) (u : ℝ → ι → ℂ) (t : ℝ) :
    weighted Z u t = Expansion.weight Z (-t) * u t := by
  rw [weighted,mul_comm]
  refine congrArg (· * u t) (funext fun z => ?_)
  change Complex.exp (-(t:ℂ) * Z z) = Complex.exp (↑(-t) * Z z)
  rw [Complex.ofReal_neg]

variable (x : ι → Point n Y) (i : Fin (n+1)) {l : Filter ι}
    (hz : Tendsto (Complex.re ∘ (Layout.coord i ∘ x)) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}

theorem OutputTree.read (t : ℝ) : Layout.sidePiece i D.tree t ∘ x =
    weighted (Layout.coord i ∘ x) (readCoeff (pullAt x) (S.output C H E)) t := by
  rw [weighted_eq,Layout.sidePiece,D.coeff]; rfl

include hz in
theorem OutputTree.transition
    (hp : S.BandSolve hz (pullAt x) d K V v C H)
    (hf : S.BandRows hz (pullAt x) d (F ∘ x) W w E) (t : ℝ) :
    Expansion.Estimate l (Layout.height i ∘ x) (Layout.sideTail i D.tree t ∘ x) t := by
  have he := hp.output hf t
  have hh : Layout.sideTail i D.tree t ∘ x =
      F ∘ x - ∑ p ∈ S.realSupport.cut t,weighted (Layout.coord i ∘ x) (readCoeff (pullAt x) (S.output C H E)) p := by
    unfold Layout.sideTail
    rw [D.support,D.field]
    funext u
    simp only [comp_apply,Pi.sub_apply,Finset.sum_apply]
    exact congrArg (F (x u) - ·) (Finset.sum_congr rfl fun p _ => congrFun (D.read x i p) u)
  rw [hh]; exact he

end Hilbert16.Flags.Spectrum
