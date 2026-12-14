module

public import Hilbert16.Flags.ScalarTracks
public import Hilbert16.Flags.TaylorSlope

@[expose] public section

/-! Initial positive precision for the jump between two roots.
It depends only on the support of the equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}
variable {D : Support} (hD : D.set ⊆ Ici 0)
    (he : ∀ p ∉ D.set, v p = 0) (hv : Support.Transitions l (Complex.re ∘ Z) K D (weighted Z v))
include hz hD he hv

theorem scalar_begin {a : ℝ} (hgap : D.cut a = D.cut 0) :
    (valueGrade hz).holds a (K - v 0) := by
  have ht : ∑ t ∈ D.cut 0, weighted Z v t = v 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [weighted]
    · intro p hp hn
      obtain ⟨h,h'⟩ := Support.mem_cut.mp hp
      exact (hn (h'.antisymm (hD h))).elim
    intro h
    rw [weighted,he 0 (fun hh => h (Support.mem_cut.mpr ⟨hh,le_rfl⟩)),zero_mul]
  have hh := hv a
  rw [hgap,ht] at hh
  exact Implicit.Rate.of_estimate hh hz

theorem scalar_displacement (j : ScalarTrack hz φ 0 d v C) {J : ℂ} (hJ : J ≠ 0)
    (hder : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J))
    {a : ℝ} (hgap : D.cut a = D.cut 0) (hk : (valueGrade hz).holds a K)
    (h₀ : (valueGrade hz).holds a (φ (C 0 0))) : Implicit.Rate l (Complex.re ∘ Z) a d := by
  let G := valueGrade hz
  have h := G.sub hk (scalar_begin hz hD he hv hgap)
  rw [sub_sub_cancel] at h
  have ht := G.sub h (j.parent a)
  rw [sub_sub_cancel] at ht
  have hc := j.child 0 a
  rw [rate_zero] at hc
  have hi := G.add hc h₀
  rw [sub_add_cancel] at hi
  have hu : TaylorTrack.coeff j.values 0 = fun i => j.values 0 i 0 := by ext; simp [TaylorTrack.coeff]
  rw [hu] at hi
  exact j.valid.displacement hz hJ hder (G.sub ht hi)

end Hilbert16.Flags.Spectrum
