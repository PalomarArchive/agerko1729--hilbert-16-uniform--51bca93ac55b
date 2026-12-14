module

public import Hilbert16.Flags.ScalarBounds

@[expose] public section

/-! Quantitative scalar comparison at a prescribed accuracy,
allowing the input formula for the Jacobian inverse to differ
from an actual reciprocal by a flat error. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

variable (G : Grade T) {φ : R →+* T} {χ : Multiplicative (Exponent 1) →* T}
    {C E : ScalarArray R} {H : R} {κ : ℝ} {N : ℕ} {d : T} {a b : ℝ}
    (hz : ∀ p, G.holds p.head (χ (.ofAdd p)))
    (hc : S.TaylorIn (G.slow φ) C κ N) (hi : H ∈ G.slow φ)
    (hw : S.budget Unit κ ⊆ short Unit N)

variable (hκ : 0 < κ) (hN : 1 < N) (hb : 0 < b) (ha : a ≤ κ)
    (hd : G.holds b d) (hu : G.holds a (φ (C 0 0)))
    (hv : G.holds a (1 - φ H * φ (C 0 1)))
    (hf : G.holds a (S.waveSum φ χ C κ N d))
include hz hc hi hw hκ hN hb ha hd hu hv hf

theorem scalar_compare (i : Unit) : G.holds a (d - S.value φ χ κ (S.jump C H i)) := by
  have hh := S.scalar_bounds G hz hc hi
  apply S.compare_frozen (S.terms_regular C H) hw (by simp) hh hb ha (fun _ => hd) _ i
  intro i
  rw [S.scalar_model φ χ C H κ N d hκ hN,
    show d + φ H * (S.waveSum φ χ C κ N d - φ (C 0 0) - φ (C 0 1) * d) =
      φ H * (S.waveSum φ χ C κ N d - φ (C 0 0)) + (1 - φ H * φ (C 0 1)) * d by ring]
  exact G.add (G.left hi (G.sub hf hu)) (G.right hv (G.weaken hd hb.le))

theorem output_compare (he : S.TaylorIn (G.slow φ) E κ N) :
    G.holds a (S.waveSum φ χ E κ N d - S.value φ χ κ (S.output C H E)) := by
  have hj := S.jump_pos C H
  have hh := S.scalar_bounds G hz hc hi
  let x := fun i => S.value φ χ κ (S.jump C H i)
  have h₀ (p) (hp : p ∈ S.below κ) : 0 ≤ p.head :=
    le_of_not_gt fun hlt => (S.nonneg (S.mem_below.mp hp).1).not_gt (head_lt_head.mp hlt)
  have hx (i) : G.holds 0 (x i) := S.value_bound hh (hc.jump hi hw i) (fun p hp _ => h₀ p hp)
  have hd' (i) : G.holds a ((fun _ : Unit => d) i - x i) :=
    S.scalar_compare G hz hc hi hw hκ hN hb ha hd hu hv hf i
  let v := fun w => S.value φ χ κ (S.packet E w)
  have hs : G.holds a (S.waveSum φ χ E κ N d - ∑ w ∈ short Unit N,v w * (w.map x).prod) := by
    rw [waveSum_words,← Finset.sum_sub_distrib]
    apply G.sum
    intro w hw'
    rw [← mul_sub]
    exact G.left (S.value_bound hh (he.packet w hw') (fun p hp _ => h₀ p hp))
      (G.difference (fun _ => G.weaken hd hb.le) hx hd' w)
  have ht := S.subst_bound (S.packet E) (S.jump C H) φ χ G (S.packet_on E) hj hw hz he.packet (hc.jump hi hw)
  have hg := G.add hs (G.weaken ht ha)
  rwa [sub_add_sub_cancel] at hg

end Hilbert16.Flags.Spectrum
