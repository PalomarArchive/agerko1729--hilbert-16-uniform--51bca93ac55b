module

public import Hilbert16.Flags.ScalarRates

@[expose] public section

/-! Strict truncations at positive ceilings and estimates at
closed real cutoffs are interchangeable, including the
possibly empty cut below zero. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)

theorem before_cut {r : ℝ} : ∃ κ > r, S.before κ = S.realSupport.cut r := by
  obtain ⟨κ,hκ,he⟩ := S.realSupport.right_gap r
  refine ⟨κ,hκ,Finset.ext fun p => ?_⟩
  simp only [S.mem_before,Support.mem_cut]
  exact ⟨fun h => Support.mem_cut.mp (he ▸ Support.mem_cut.mpr ⟨h.1,h.2.le⟩),fun h => ⟨h.1,h.2.trans_lt hκ⟩⟩

def AllValues (G : Grade T) (A : T) (row : ℝ → T) :=
  ∀ κ > 0,G.holds κ (A - ∑ p ∈ S.before κ,row p)

variable {S} {A : ι → ℂ} {row : ℝ → ι → ℂ}
    (hr : ∀ p ∈ S.realSupport.set, (valueGrade hz).holds p (row p))
include hz hr

theorem transitions_all {U : Support} (hu : U.set ⊆ S.realSupport.set) (he : ∀ p ∉ U.set, row p = 0)
    (h : Support.Transitions l (Complex.re ∘ Z) A U row) : S.AllValues (valueGrade hz) A row := by
  intro κ _
  let G := valueGrade hz
  have hm : G.holds κ (A - ∑ p ∈ S.realSupport.cut κ,row p) := by
    have ht : ∑ p ∈ U.cut κ,row p = ∑ p ∈ S.realSupport.cut κ,row p := by
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        exact Support.mem_cut.mpr ⟨hu (Support.mem_cut.mp hp).1,(Support.mem_cut.mp hp).2⟩
      intro p hp hn
      exact he p fun hf => hn (Support.mem_cut.mpr ⟨hf,(Support.mem_cut.mp hp).2⟩)
    rw [← ht]
    exact Implicit.Rate.of_estimate (h κ) hz
  by_cases hκ : κ ∈ S.realSupport.set
  · have hh : S.realSupport.cut κ = insert κ (S.before κ) := by
      ext p; simp only [Support.mem_cut,Finset.mem_insert,mem_before,le_iff_lt_or_eq]; grind
    rw [hh,Finset.sum_insert (by simp)] at hm
    have ht := G.add hm (hr κ hκ)
    rwa [show A - (row κ + ∑ p ∈ S.before κ,row p) + row κ = A - ∑ p ∈ S.before κ,row p by abel] at ht
  have hh : S.realSupport.cut κ = S.before κ := by
    ext p; simp only [Support.mem_cut,mem_before,le_iff_lt_or_eq]; grind
  rwa [hh] at hm

theorem AllValues.transitions (h : S.AllValues (valueGrade hz) A row) :
    Support.Transitions l (Complex.re ∘ Z) A S.realSupport row := by
  intro r
  let G := valueGrade hz
  have toEstimate {f : ι → ℂ} {a : ℝ} (hf : G.holds a f) (ht : r < a) :
      Expansion.Estimate l (Complex.re ∘ Z) f r := ⟨0,by simpa only [zero_sub,neg_mul] using hf r ht⟩
  rcases le_or_gt 0 r with ht|ht
  · obtain ⟨κ,hκ,he⟩ := S.before_cut (r := r)
    rw [← he]
    exact toEstimate (h κ (ht.trans_lt hκ)) hκ
  have he : S.realSupport.cut r = ∅ := by
    ext p; simp only [Support.mem_cut,Finset.notMem_empty,iff_false,not_and]
    exact fun hp => (ht.trans_le (S.realSupport_nonneg hp)).not_ge
  rw [he,Finset.sum_empty,sub_zero]
  have hu : G.holds 0 (∑ p ∈ S.before 1,row p) :=
    G.sum fun p hp => G.weaken (hr p (S.mem_before.mp hp).1) (S.realSupport_nonneg (S.mem_before.mp hp).1)
  exact toEstimate (by simpa using G.add (G.weaken (h 1 zero_lt_one) zero_le_one) hu) ht

end Hilbert16.Flags.Spectrum
