module

public import Hilbert16.Flags.ScalarOutput
public import Hilbert16.Flags.TaylorTrackBound

@[expose] public section

/-! From uniform Taylor tracks to values on a frozen trial.
A child representative can have flat errors at either endpoint. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
variable (φ : R →+* (ι → ℂ)) {d : ι → ℂ} {b : ℝ} {C E : ScalarArray R}
    {K F : ι → ℂ} {H : R} {v w : ℝ → ι → ℂ}

structure ScalarTrack (p : ℝ) (d : ι → ℂ) (v : ℝ → ι → ℂ) (C : ScalarArray R) where
  values : ℕ → ι → ℝ → ℂ
  valid : TaylorTrack l (Complex.re ∘ Z) d values
  child : ∀ k a, (valueGrade hz).holds a (TaylorTrack.coeff values k - φ (C (rate p) k))
  parent : ∀ a, (valueGrade hz).holds a (v p - fun i => values 0 i 1)

variable {hz φ} {p : ℝ}
namespace ScalarTrack
variable (j : ScalarTrack hz φ p d v C)
include j

theorem slow (k : ℕ) : (valueGrade hz).holds 0 (φ (C (rate p) k)) := by
  have hh := (valueGrade hz).sub (j.valid.slow hz k) (j.child k 0)
  rwa [sub_sub_cancel] at hh

theorem taylor (hb : 0 ≤ b) (hd : Implicit.Rate l (Complex.re ∘ Z) b d) (n : ℕ) :
    (valueGrade hz).holds (n*b) (v p - ∑ k ∈ Finset.range n, φ (C (rate p) k) * d^k) := by
  let G := valueGrade hz
  have hp (k : ℕ) : G.holds 0 (d^k) := by
    induction k with
    | zero => simpa only [pow_zero] using G.one
    | succ k ih => rw [pow_succ]; exact G.left ih (hd.weaken hb)
  have hc : G.holds (n*b) (∑ k ∈ Finset.range n, (TaylorTrack.coeff j.values k - φ (C (rate p) k)) * d^k) :=
    G.sum fun k _ => G.right (j.child k _) (hp k)
  have hh := G.add (G.add (j.parent (n*b)) (j.valid.endpoint hz hd n)) hc
  simpa only [sub_mul,Finset.sum_sub_distrib,sub_add_sub_cancel] using hh

end ScalarTrack

theorem track_trial {D : Support} (hD : D.set ⊆ S.realSupport.set) (he : ∀ p ∉ D.set, v p = 0)
    (hv : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z v))
    (hb : 0 ≤ b) (hd : Implicit.Rate l (Complex.re ∘ Z) b d)
    (hj : ∀ p ∈ S.realSupport.set, Nonempty (ScalarTrack hz φ p d v C)) :
    S.ScalarTrial (valueGrade hz) φ (JetRate.character Z) d b F C (v ∘ head) := by
  apply S.read_trial hz φ hD he hv
  · intro p hp k
    obtain ⟨j⟩ := hj p.head ⟨p,hp,rfl⟩
    have ht := j.slow k
    rw [rate_head] at ht; exact ht
  intro p hp n _
  obtain ⟨j⟩ := hj p.head ⟨p,hp,rfl⟩
  have ht := j.taylor hb hd n
  rw [rate_head] at ht; exact ht

end Hilbert16.Flags.Spectrum
