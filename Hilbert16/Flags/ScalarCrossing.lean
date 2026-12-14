module

public import Hilbert16.Flags.ScalarSection
public import Hilbert16.Flags.Crossing

@[expose] public section

/-! Evaluate the jump coefficients at the child input, which may
differ from the input at which the parent is read. -/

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

variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}

theorem OutputTree.crossing
    (hp : S.BandSolve hz (pullAt y) d K V v C H)
    (hf : S.BandRows hz (pullAt y) d (F ∘ x) W w E) :
    Tree.Crossing x y Z l D.tree := by
  have he : Tree.crossingTerm y Z D.tree = weighted Z (readCoeff (pullAt y) (S.output C H E)) := by
    funext t
    rw [Tree.crossingTerm,weighted_eq,D.coeff]
    rfl
  unfold Tree.Crossing
  rw [D.field,D.support,he]
  exact hp.output hf

end Hilbert16.Flags.Spectrum
