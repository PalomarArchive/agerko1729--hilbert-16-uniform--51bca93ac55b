module

public import Hilbert16.Continuation.Reduction
public import Hilbert16.Expansion.Quasianalytic

@[expose] public section

/-!
# From zero arrays to a contradiction at an isolated hit (§14.31)

The arrays and the domains are allowed to depend on the test.
All sufficient gluing and maximum-principle inputs are explicit.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Continuation

variable {X E : Type} [TopologicalSpace X] [Zero E] {f : X → E} {x : X}
  {ι A : Type*} [Zero A]

/-- Supply all-orders gluing data and the defect-free root domain
instead of a flatness hypothesis on the test. -/
def flatRootOfArray (H : Hit f x) (C : Expansion.Chart ι A)
    (h : C.AllOrders) (i : ι) (hi : C.ZeroAt i) (S : Maximum.Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u)
    (he : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : FlatRoot H where
  S := S
  holomorphic := hg
  noDefects := hq
  connected := hp
  ray := hr
  scale := (C.level i).scale
  flat := by
    intro N hN
    obtain ⟨B,hB⟩ := C.flat h hi N hN
    refine ⟨B,?_⟩
    filter_upwards [he,hB] with u hu hb
    rwa [hu.1]
  comparison := he.mono fun _ h => h.2
  edge := a
  edge_nonneg := ha
  boundary := hb
  inner := ht

theorem not_isolated_of_zero_array (H : Hit f x) (C : Expansion.Chart ι A)
    (h : C.AllOrders) (i : ι) (hi : C.ZeroAt i) (S : Maximum.Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u)
    (he : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : x ∉ isolatedZeros f :=
  H.not_isolated (flatRootOfArray H C h i hi S hg hq hp hr he a ha hb ht).zero

end Hilbert16.Continuation
