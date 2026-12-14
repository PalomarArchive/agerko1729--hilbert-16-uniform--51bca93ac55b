module

public import Hilbert16.Flags.ScalarModel

@[expose] public section

/-! The same formal coefficients apply on every filter on which
the indicated finite input lists have the growth estimates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

def TaylorIn (A : Subring R) (C : ScalarArray R) (κ : ℝ) (N : ℕ) :=
  ∀ p ∈ S.below κ, ∀ k < N, C p k ∈ A

variable {S} {C : ScalarArray R} {A : Subring R} {H : R} {κ : ℝ} {N : ℕ}

theorem TaylorIn.packet (h : S.TaylorIn A C κ N) :
    ∀ w ∈ short Unit N, ∀ p ∈ S.below κ, (S.packet C w).coeff p ∈ A := by
  intro w hw p hp
  rw [S.packet_coeff C w (S.mem_below.mp hp).1]
  exact h p hp _ (mem_short.mp hw)

theorem TaylorIn.rest (h : S.TaylorIn A C κ N) (hi : H ∈ A) : S.TaylorIn A (restArray C H) κ N := by
  intro p hp k hk
  unfold restArray; split
  · exact A.zero_mem
  exact A.mul_mem hi (h p hp k hk)

theorem scalar_inverse_mem (A : Subring R) (i j : Unit) : (1 : Matrix Unit Unit R)⁻¹ i j ∈ A := by
  rw [inv_one,Subsingleton.elim j i,Matrix.one_apply_eq]; exact A.one_mem

theorem TaylorIn.jump (hc : S.TaylorIn A C κ N) (hi : H ∈ A) (hw : S.budget Unit κ ⊆ short Unit N) :
    ∀ i, ∀ p ∈ S.below κ, (S.jump C H i).coeff p ∈ A :=
  S.implicitRoot_mem A _ _ (S.terms_regular _ _) hw (scalar_inverse_mem A) (fun _ => (hc.rest hi).packet)

theorem TaylorIn.output {E : ScalarArray R} (hc : S.TaylorIn A C κ N) (hi : H ∈ A) (he : S.TaylorIn A E κ N)
    (hw : S.budget Unit κ ⊆ short Unit N) : ∀ p ∈ S.below κ, (S.output C H E).coeff p ∈ A := by
  intro p hp
  rw [Spectrum.output,← S.coeff_polynomial (S.packet_on E) (S.jump_pos C H) hw (S.mem_below.mp hp).2]
  exact S.polynomial_mem _ _ A he.packet (hc.jump hi hw) p

variable (S)
variable (G : Grade T) {φ : R →+* T} {χ : Multiplicative (Exponent 1) →* T}
    {C E : ScalarArray R} {H : R} {κ : ℝ} {N : ℕ} {d : T} {a b : ℝ}
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p)))
    (hc : S.TaylorIn (G.slow φ) C κ N) (hi : H ∈ G.slow φ)
    (hw : S.budget Unit κ ⊆ short Unit N)
include hz hc hi in
theorem scalar_bounds : S.Bounds G φ χ κ (1 : Matrix Unit Unit R) (S.scalarTerms C H) (short Unit N) := by
  refine ⟨hz,?_,scalar_inverse_mem _,fun _ => (hc.rest hi).packet⟩
  intro i j; rw [Subsingleton.elim j i,Matrix.one_apply_eq]; exact (G.slow φ).one_mem

end Hilbert16.Flags.Spectrum
