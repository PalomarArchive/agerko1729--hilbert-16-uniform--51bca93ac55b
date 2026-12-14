module

public import Hilbert16.Flags.ScalarStart

@[expose] public section

/-! Passing a regular equation and any evaluated field through
a change of band. The coefficient formula is independent of
the sample filter, trial radius and requested precision. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) (d : ι → ℂ) (F : ι → ℂ) (D : Support) (v : ℝ → ι → ℂ) (C : ScalarArray R)

structure BandRows : Prop where
  contains : D.set ⊆ S.realSupport.set
  zero : ∀ p ∉ D.set,v p = 0
  transition : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v)
  track : ∀ p ∈ S.realSupport.set, Nonempty (ScalarTrack hz φ p d v C)

structure BandSolve (H : R) : Prop extends S.BandRows hz φ d F D v C where
  solutions : ∀ a, (valueGrade hz).holds a F ∧ (valueGrade hz).holds a (φ (C 0 0))
  regular : ∀ a, (valueGrade hz).holds a (1 - φ H * φ (C 0 1))
  slow : (valueGrade hz).holds 0 (φ H)
  slope : ∃ (j : ScalarTrack hz φ 0 d v C) (J : ℂ), J ≠ 0 ∧ Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)

variable {S hz φ d F D v C} {H : R}
  (h : S.BandSolve hz φ d F D v C H) {K : ι → ℂ} {E : Support} {w : ℝ → ι → ℂ} {A : ScalarArray R}
  (f : S.BandRows hz φ d K E w A)
include h

theorem BandSolve.pivot {a : ℝ} (ha : 0 < a) (hgap : D.cut a = D.cut 0) :
    S.ScalarPivot (valueGrade hz) φ (JetRate.character Z) d a F C H (v ∘ head) := by
  obtain ⟨j,J,hJ,ht⟩ := h.slope
  have hd := scalar_displacement hz φ (h.contains.trans S.realSupport_nonneg) h.zero h.transition
    j hJ ht hgap (h.solutions a).1 (h.solutions a).2
  exact ⟨S.track_trial h.contains h.zero h.transition ha.le hd h.track,frozen_value hz,ha,hd,h.slow,
    fun a => (h.solutions a).1,fun a => (h.solutions a).2,h.regular⟩

theorem BandSolve.jump :
    Support.Transitions l (Complex.re ∘ Z) d S.realSupport (weighted Z (readCoeff φ (S.jump C H ()))) := by
  obtain ⟨a,ha,hg⟩ := D.right_gap 0
  exact (h.pivot ha hg).transition

include f in
theorem BandSolve.output :
    Support.Transitions l (Complex.re ∘ Z) K S.realSupport (weighted Z (readCoeff φ (S.output C H A))) := by
  obtain ⟨a,ha,hg⟩ := D.right_gap 0
  have hu := h.pivot ha hg
  exact hu.read_output (S.track_trial f.contains f.zero f.transition ha.le hu.near f.track)

end Hilbert16.Flags.Spectrum
