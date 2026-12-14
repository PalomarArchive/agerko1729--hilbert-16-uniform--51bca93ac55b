module

public import Hilbert16.Flags.RootTransition

@[expose] public section

/-!
# The regular solve from the unnormalized Taylor coefficients

The central sheet solves the zero-exponent equation. Its linear
part determines the Jacobian. Subtract this part exactly once,
and apply the finite-word recursion to the remainder. The choice
of the coefficient ring and these operations precede the test.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
  (C : I → Exponent 1 → List I → R)

def jac : Matrix I I R := fun i j => C i 0 [j]

def coefficients (i : I) (w : List I) : Series 1 R := by
  classical
  refine Series.ofCoeff (fun p => if p ∈ S.M then
    C i p w - (if p = 0 then linear (jac C i) w else 0) else 0) (S.tree.mono ?_)
  intro p hp
  by_contra h
  change p ∉ S.M at h
  exact hp (by simp [h])

theorem coefficients_on (i : I) (w : List I) : S.On (S.coefficients C i w) := by
  classical
  intro p hp
  by_contra h
  change p ∉ S.M at h
  apply hp
  change (if p ∈ S.M then _ else 0) = 0
  simp [h]

theorem coeff_coefficients (i : I) (w : List I) {p : Exponent 1} (hp : p ∈ S.M) :
    (S.coefficients C i w).coeff p =
      C i p w - (if p = 0 then linear (jac C i) w else 0) := by
  classical
  change (if p ∈ S.M then _ else 0) = _
  rw [ite_eq_left hp]

theorem coefficients_regular (h₀ : ∀ i, C i 0 [] = 0) : S.Regular (S.coefficients C) where
  supports := S.coefficients_on C
  constant i := by simp [S.coeff_coefficients C i [] S.M.zero_mem,h₀,TrialSegment.linear]
  linear i j := by simp [S.coeff_coefficients C i [j] S.M.zero_mem,TrialSegment.linear,jac]

def correction : I → Series 1 R := S.implicitRoot (jac C) (S.coefficients C)

theorem correction_increment (i : I) : S.Increment (S.correction C i) :=
  S.implicitRoot_increment _ _ _

theorem correction_solves (h₀ : ∀ i, C i 0 [] = 0) (hJ : IsUnit (jac C).det) :
    S.Equation (jac C) (S.coefficients C) (S.correction C) :=
  S.implicitRoot_eq _ _ hJ (S.coefficients_regular C h₀)

theorem coefficients_mem (H : Subring R) {κ : ℝ} {N : ℕ} (hκ : 0 < κ) (hN : 1 < N)
    (h : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N, C i p w ∈ H) :
    (∀ i j, jac C i j ∈ H) ∧
      (∀ i w, w ∈ short I N → ∀ p ∈ S.below κ, (S.coefficients C i w).coeff p ∈ H) := by
  have hj (i j) : jac C i j ∈ H :=
    h i 0 (S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩) [j] (mem_short.mpr hN)
  refine ⟨hj,fun i w hw p hp => ?_⟩
  rw [S.coeff_coefficients C i w (S.mem_below.mp hp).1]
  apply H.sub_mem (h i p hp w hw)
  split
  · apply H.sum_mem
    intro j _
    split
    · exact hj i j
    · exact H.zero_mem
  · exact H.zero_mem

variable {ι : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {r : R → X → ℂ} (hr : ∀ u, toBand l x (r u) = φ u)
  {κ a b : ℝ} {k N : ℕ} {Z : X → ℂ}
  {K : I → Exponent 1 → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}
include hr

omit [NormedSpace ℝ X] in
theorem wave_of_coefficients (i : I) (p : Exponent 1) (hp : p ∈ S.M) (w : List I) :
    toBand l x (waveCoeff r (jac C) (S.coefficients C) i p w) = φ (C i p w) := by
  have hl : toBand l x (linear (fun j => r (jac C i j)) w) = φ (linear (jac C i) w) := by
    simp only [TrialSegment.linear,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [hr]
  rw [waveCoeff,map_add,hr,S.coeff_coefficients C i w hp,map_sub]
  split <;> simp [hl]

include hU

/-- The finite-jet comparison from the array of independent
Taylor coefficients. The finite order can always be chosen by
`TrialSegment.choose_order`. -/
theorem coefficient_root (h₀ : ∀ i, C i 0 [] = 0) (hJ : IsUnit (jac C).det)
    (hW : S.budget I κ ⊆ short I N) (hκ : 0 < κ) (ha : a ≤ κ)
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (hi : ∀ i j, JetRate l U x 0 k 0 (r ((jac C)⁻¹ i j)))
    (hc : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N, JetRate l U x 0 k 0 (r (C i p w)))
    (ht : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - r (C i p w))) (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.correction C i)) := by
  let G := bandGrade hU x 0 k
  obtain ⟨h₁,h₂⟩ := S.coefficients_mem C (G.slow φ) hκ hp.order
    (fun i p h₁ w h₂ => ⟨_,hr _,hc i p h₁ w h₂⟩)
  have hb : S.Bounds G φ (frozen l x Z) κ (jac C) (S.coefficients C) (short I N) :=
    ⟨frozen_bound hU hz he,h₁,fun i j => ⟨_,hr _,hi i j⟩,h₂⟩
  refine S.transition_root hU hr (S.coefficients_regular C h₀) hJ hW hκ ha hb hp ?_ i
  intro j p hm w hw
  apply (ht j p hm w hw).congr
  apply toBand_eq.mp
  rw [map_sub,map_sub,hr,S.wave_of_coefficients C hr j p (S.mem_below.mp hm).1 w]

end Hilbert16.Flags.Spectrum
