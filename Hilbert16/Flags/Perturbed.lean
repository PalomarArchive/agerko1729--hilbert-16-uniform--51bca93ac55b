module

public import Hilbert16.Flags.ComplexWords

@[expose] public section

/-!
# The finite expansion of a perturbed root

The equation on the trial segment holds the monomial fixed at
its value on the earlier sheet. Its endpoint residual comes from
the transition of the equation. The initial Taylor coefficients
are compared with the fixed array and all conjugate words are
charged to the error. The coefficient recursion, finite residual
and comparison of root jets use the same frozen character.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {ι I R : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {κ a b : ℝ} {k N : ℕ} {J : Matrix I I R}
  {B : I → List I → Series 1 R} {r : R → X → ℂ} {Z : X → ℂ}
  {F : I → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}

structure Perturbation (l : Filter ι) (U : ι → ℝ) (x : ι → X)
    (r : R → X → ℂ) (Z : X → ℂ) (J : Matrix I I R) (B : I → List I → Series 1 R)
    (κ a b : ℝ) (k N : ℕ) (F : I → X → (I → ℂ) → ℂ) (c d : X → I → ℂ) : Prop where
  order : 1 < N
  accuracy : a ≤ N*b
  positive : 0 < b
  trial : ∀ i, Trial (F i) c d l U x k N
  smooth : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p)
  small : ∀ i, JetRate l U x 0 k b (fun z => d z i)
  endpoint : ∀ i, JetRate l U x 0 k a (fun z => F i z (c z + d z))
  discarded : ∀ i w, w ∈ lost (Embedding.inl : I ↪ I ⊕ I) N →
    JetRate l U x 0 k a (scaled (along (F i) c d) w)
  retained : ∀ i w, w ∈ short I N → JetRate l U x 0 k a
    (scaled (along (F i) c d) (w.map Sum.inl) - S.modelCoeff r Z κ J B i w)

include hU in
theorem perturbed_residual (h : S.Perturbation l U x r Z J B κ a b k N F c d) (i : I) :
    JetRate l U x 0 k a (S.physicalModel r Z κ J B (short I N) (fun j z => d z j) i) := by
  let e : I ↪ I ⊕ I := Embedding.inl
  have hd := (h.trial i).data hU h.smooth h.small
  have hr := hd.project hU h.positive.le h.accuracy e (S.modelCoeff r Z κ J B i)
    (h.discarded i) (h.retained i)
  have he : cut 1 (along (F i) c d []) = fun z => F i z (c z+d z) := by
    funext z
    simp [cut,along,partialWord,TrialSegment.segment]
  rw [he] at hr
  let G := JetRate.grade l U hU x 0 k
  have H := G.sub (h.endpoint i) hr
  rw [sub_sub_cancel] at H
  rw [physicalModel_eq _ _ _ _ _ _ _ _ h.order]
  exact H

/-- Proposition 7.44 in terms of independent finite Taylor jets
on the segment. The canonical coefficients do not depend on
the order, exponent ceiling, or target accuracy. -/
theorem perturbed_root (hφ : ∀ u, toBand l x (r u) = φ u)
    (h : S.Regular B) (hJ : IsUnit J.det) (hW : S.budget I κ ⊆ short I N) (ha : a ≤ κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.Perturbation l U x r Z J B κ a b k N F c d) (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.implicitRoot J B i)) :=
  S.compare_physical hU r Z hφ h hW hJ hc hp.positive ha
    (fun j => (hp.small j).weaken hp.positive.le) (fun j => (hp.small j).value)
    (S.perturbed_residual hU hp) i

end Hilbert16.Flags.Spectrum
