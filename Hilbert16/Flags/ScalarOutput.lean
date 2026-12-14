module

public import Hilbert16.Flags.ScalarRead

@[expose] public section

/-! Root and constrained field transitions with coefficients
belonging to the algebra of next-band values. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)


variable {S} {A : Subring R} {C E : ScalarArray R} {H : R}
  (hc : ∀ p ∈ S.M, ∀ k, C p k ∈ A) (hi : H ∈ A)
  (he : ∀ p ∈ S.M, ∀ k, E p k ∈ A)
include hc hi in
theorem jump_mem (p) (hp : p ∈ S.M) : (S.jump C H ()).coeff p ∈ A := by
  obtain ⟨N,_,_,hW⟩ := choose_order (S.budget Unit (p.head+1)) 0 1 zero_lt_one
  have h : S.TaylorIn A C (p.head+1) N := fun p hp k _ => hc p (S.mem_below.mp hp).1 k
  exact h.jump hi hW () p (S.mem_below.mpr ⟨hp,lt_add_one _⟩)

include hc hi he in
theorem output_mem (p) (hp : p ∈ S.M) : (S.output C H E).coeff p ∈ A := by
  obtain ⟨N,_,_,hW⟩ := choose_order (S.budget Unit (p.head+1)) 0 1 zero_lt_one
  have h : S.TaylorIn A C (p.head+1) N := fun p hp k _ => hc p (S.mem_below.mp hp).1 k
  exact h.output hi (fun p hp k _ => he p (S.mem_below.mp hp).1 k) hW p (S.mem_below.mpr ⟨hp,lt_add_one _⟩)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable {hz} {φ : R →+* (ι → ℂ)} {d : ι → ℂ} {b : ℝ}
    {K F : ι → ℂ} {v w : Exponent 1 → ι → ℂ}
    (h : S.ScalarPivot (valueGrade hz) φ (JetRate.character Z) d b K C H v)
    (f : S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F E w)
include h

theorem ScalarPivot.transition :
    Support.Transitions l (Complex.re ∘ Z) d S.realSupport (weighted Z (readCoeff φ (S.jump C H ()))) :=
  S.read_value hz φ _ (jump_mem h.coeff h.slow) (fun _ hκ => h.variation hκ)

include f in
theorem ScalarPivot.read_output :
    Support.Transitions l (Complex.re ∘ Z) F S.realSupport (weighted Z (readCoeff φ (S.output C H E))) :=
  S.read_value hz φ _ (output_mem h.coeff h.slow f.coeff) (fun _ hκ => h.evaluation f hκ)

end Hilbert16.Flags.Spectrum
