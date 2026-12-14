module

public import Hilbert16.Flags.ScalarCompare

@[expose] public section

/-! A transition on a trial graph. The character is evaluated at
the actual root and is held fixed during Taylor substitution.
Only value estimates are required of the child rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

variable (G : Grade T) (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)
  (d : T) (b : ℝ) (K : T) (C : ScalarArray R)

structure ScalarTrial (row : Exponent 1 → T) : Prop where
  tail : ∀ κ > 0, G.holds κ (K - ∑ p ∈ S.below κ, row p * χ (.ofAdd p))
  coeff : ∀ p ∈ S.M, ∀ k, C p k ∈ G.slow φ
  taylor : ∀ p ∈ S.M, ∀ n : ℕ, 0 < n → G.holds (n*b) (row p - ∑ k ∈ Finset.range n, φ (C p k) * d^k)

namespace ScalarTrial
variable {S G φ χ d b K C} {row : Exponent 1 → T} (h : S.ScalarTrial G φ χ d b K C row)
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p))) {κ : ℝ} {N : ℕ}
include h

theorem finite : S.TaylorIn (G.slow φ) C κ N :=
  fun p hp k _ => h.coeff p (S.mem_below.mp hp).1 k

include hz in
theorem residual (hκ : 0 < κ) (hN : 0 < N) (hn : κ ≤ N*b) :
    G.holds κ (K - S.waveSum φ χ C κ N d) := by
  have hs : G.holds κ ((∑ p ∈ S.below κ, row p * χ (.ofAdd p)) - S.waveSum φ χ C κ N d) := by
    rw [waveSum,← Finset.sum_sub_distrib]
    apply G.sum
    intro p hp
    rw [← sub_mul]
    have hp' := (S.mem_below.mp hp).1
    have ht : 0 ≤ p.head := le_of_not_gt fun he => (S.nonneg hp').not_gt (head_lt_head.mp he)
    exact G.right (G.weaken (h.taylor p hp' N hN) hn) (G.weaken (hz p) ht)
  simpa only [sub_add_sub_cancel] using G.add (h.tail κ hκ) hs
end ScalarTrial

structure ScalarPivot (inv : R) (row : Exponent 1 → T)  : Prop extends S.ScalarTrial G φ χ d b K C row where
  waves : ∀ p, G.holds p.head (χ (.ofAdd p))
  pos : 0 < b
  near : G.holds b d
  slow : inv ∈ G.slow φ
  flat : ∀ a, G.holds a K
  solved : ∀ a, G.holds a (φ (C 0 0))
  regular : ∀ a, G.holds a (1 - φ inv * φ (C 0 1))

namespace ScalarPivot
variable {S G φ χ d b K C} {H : R} {row : Exponent 1 → T} (h : S.ScalarPivot G φ χ d b K C H row)
    {F : T} {E : ScalarArray R} {other : Exponent 1 → T}
    (he : S.ScalarTrial G φ χ d b F E other) {κ : ℝ} (hκ : 0 < κ)
include h hκ

theorem small {N : ℕ} (hN : 1 < N) (hn : κ ≤ N*b) : G.holds κ (S.waveSum φ χ C κ N d) := by
  simpa only [sub_sub_cancel] using G.sub (h.flat κ) (h.toScalarTrial.residual h.waves hκ (by omega) hn)

theorem variation : G.holds κ (d - S.value φ χ κ (S.jump C H ())) := by
  obtain ⟨N,hN,hn,hW⟩ := choose_order (S.budget Unit κ) κ b h.pos
  exact S.scalar_compare G h.waves h.toScalarTrial.finite h.slow hW hκ hN h.pos le_rfl h.near
    (h.solved κ) (h.regular κ) (h.small hκ hN hn) ()

include he in
theorem evaluation : G.holds κ (F - S.value φ χ κ (S.output C H E)) := by
  obtain ⟨N,hN,hn,hW⟩ := choose_order (S.budget Unit κ) κ b h.pos
  have ht := S.output_compare G h.waves h.toScalarTrial.finite h.slow hW hκ hN h.pos le_rfl h.near
    (h.solved κ) (h.regular κ) (h.small hκ hN hn) he.finite
  simpa only [sub_add_sub_cancel] using G.add (he.residual h.waves hκ (by omega) hn) ht
end ScalarPivot

end Hilbert16.Flags.Spectrum
