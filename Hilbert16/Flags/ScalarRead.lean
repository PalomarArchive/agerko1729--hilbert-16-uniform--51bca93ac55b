module

public import Hilbert16.Flags.ScalarTail

@[expose] public section

/-! Pass between finite real coefficient transitions and
formal scalar trials on a common generated spectrum. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)

def weighted (Z : ι → ℂ) (v : ℝ → ι → ℂ) (p : ℝ) := v p * JetRate.character Z (.ofAdd (rate p))

variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}

include hz in
theorem read_trial {D : Support} (hd : D.set ⊆ S.realSupport.set) (he : ∀ p ∉ D.set, v p = 0)
    (hv : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v))
    (hc : ∀ p ∈ S.M, ∀ k, Implicit.Rate l (Complex.re ∘ Z) 0 (φ (C p k)))
    (ht : ∀ p ∈ S.M, ∀ n : ℕ, 0 < n →
      Implicit.Rate l (Complex.re ∘ Z) (n*b) (v p.head - ∑ k ∈ Finset.range n, φ (C p k) * d^k)) :
    S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F C (v ∘ head) := by
  refine ⟨?_,hc,ht⟩
  have hu := hv.orders (hz.eventually_ge_atTop 0)
  have hh : ∀ p ∉ D.set, weighted Z v p = 0 := fun p hp => by rw [weighted,he p hp,zero_mul]
  have hr (p : ℝ) (_ : p ∈ S.realSupport.set) : (valueGrade hz).holds p (weighted Z v p) := by
    by_cases hp : p ∈ D.set
    · intro a ha
      obtain ⟨q,hq,hq'⟩ := exists_between ha
      exact (hu p hp q hq').absorb hz hq
    rw [hh p hp]; exact (valueGrade hz).zero p
  intro κ hκ
  have h := transitions_all hz hr hd hh hv κ hκ
  rw [S.sum_before] at h
  simpa only [weighted,rate_head,comp_apply] using h

def readCoeff (φ : R →+* T) (x : Series 1 R) (t : ℝ) := φ (x.coeff (rate t))

include hz in
theorem read_value (A : Series 1 R)
    (hc : ∀ p ∈ S.M, A.coeff p ∈ (valueGrade hz).slow φ)
    (hv : ∀ κ > 0, (valueGrade hz).holds κ (F - S.value φ (JetRate.character Z) κ A)) :
    Support.Transitions l (Complex.re ∘ Z) F S.realSupport (weighted Z (readCoeff φ A)) := by
  apply AllValues.transitions hz
  · intro p hp
    exact (valueGrade hz).left (hc _ (S.mem_realSupport.mp hp)) (frozen_value hz (rate p))
  intro κ hκ
  rw [S.sum_before]
  simpa only [value_eq,weighted,readCoeff,rate_head] using hv κ hκ

end Hilbert16.Flags.Spectrum
