module

public import Hilbert16.Flags.Perturbed

@[expose] public section

/-!
# Passing the transition of the equation to the perturbed sheet

Each summand of (7.17) is expanded separately in the unknown.
The evaluated monomial is independent of the Taylor unknown,
including when its value was obtained from a computed background
on the exact sheet.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {ι I R : Type*} {X : Type} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable (r : R → X → ℂ) (Z : X → ℂ) (J : Matrix I I R)
  (B : I → List I → Series 1 R) (κ : ℝ)

def waveCoeff (i : I) (p : Exponent 1) (w : List I) : X → ℂ :=
  (if p = 0 then linear (fun j => r (J i j)) w else 0) + r ((B i w).coeff p)

theorem modelCoeff_eq (hκ : 0 < κ) (i : I) (w : List I) :
    S.modelCoeff r Z κ J B i w =
      ∑ p ∈ S.below κ, waveCoeff r J B i p w * character Z (.ofAdd p) := by
  have h₀ : (0 : Exponent 1) ∈ S.below κ := S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩
  simp [modelCoeff,physical,waveCoeff,add_mul,Finset.sum_add_distrib,ite_mul,h₀]

theorem physicalModel_waves (hκ : 0 < κ) {N : ℕ} (hN : 1 < N) (D : I → X → ℂ) (i : I) :
    S.physicalModel r Z κ J B (short I N) D i =
      ∑ p ∈ S.below κ, (∑ w ∈ short I N, waveCoeff r J B i p w * (w.map D).prod) *
        character Z (.ofAdd p) := by
  rw [S.physicalModel_eq _ _ _ _ _ _ _ hN]
  simp only [S.modelCoeff_eq _ _ _ _ _ hκ, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_congr rfl fun w _ => mul_right_comm _ _ _

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {a b : ℝ} {k N : ℕ}
  {K : I → Exponent 1 → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}

def taylorCoeff (f : X → (I → ℂ) → ℂ) (c : X → I → ℂ) (w : List (I ⊕ I)) : X → ℂ :=
  fun z => (w.length.factorial : ℂ)⁻¹ * partialWord f w z (c z)

omit [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scaled_eq (f : X → (I → ℂ) → ℂ) (w : List (I ⊕ I)) :
    scaled (along f c d) w = taylorCoeff f c w := by
  funext z
  simp [scaled,taylorCoeff,along,TrialSegment.segment]

/-- Independent finite data from (7.17). Index zero is the
next-band equation. Absent indices are padded by zero. -/
structure TransitionJets (l : Filter ι) (U : ι → ℝ) (x : ι → X) (a b : ℝ) (k N : ℕ)
    (K : I → Exponent 1 → X → (I → ℂ) → ℂ) (c d : X → I → ℂ) : Prop where
  order : 1 < N
  accuracy : a ≤ N*b
  positive : 0 < b
  smooth : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p)
  small : ∀ i, JetRate l U x 0 k b (fun z => d z i)
  trial : ∀ i p, p ∈ S.below κ → Trial (K i p) c d l U x k N
  endpoint : ∀ i, JetRate l U x 0 k a
    (∑ p ∈ S.below κ, (fun z => K i p z (c z+d z)) * character Z (.ofAdd p))
  discarded : ∀ i p, p ∈ S.below κ → ∀ w ∈ lost (Embedding.inl : I ↪ I ⊕ I) N,
    JetRate l U x 0 k a (taylorCoeff (K i p) c w)

variable {r Z J B κ}

theorem transition_residual (hκ : 0 < κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (he : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - waveCoeff r J B i p w))
    (i : I) :
    JetRate l U x 0 k a (S.physicalModel r Z κ J B (short I N) (fun j z => d z j) i) := by
  let e : I ↪ I ⊕ I := Embedding.inl
  let G := JetRate.grade l U hU x 0 k
  let D := fun j z => d z j
  let T := fun p => ∑ w ∈ short I N, waveCoeff r J B i p w * (w.map D).prod
  let Y := fun p z => K i p z (c z + d z)
  have H (p) (hmem : p ∈ S.below κ) :
      G.holds a (Y p * character Z (.ofAdd p) - T p * character Z (.ofAdd p)) := by
    have hdata := (hp.trial i p hmem).data hU hp.smooth hp.small
    have hproj := hdata.project hU hp.positive.le hp.accuracy e (waveCoeff r J B i p)
      (fun w hw => by rw [scaled_eq]; exact hp.discarded i p hmem w hw)
      (fun w hw => by rw [scaled_eq]; exact he i p hmem w hw)
    have hh : cut 1 (along (K i p) c d []) = Y p := by
      funext z
      simp [Y,cut,along,partialWord,TrialSegment.segment]
    rw [hh] at hproj
    have hpos : 0 ≤ p.head := le_of_not_gt fun hlt =>
      (S.nonneg (S.mem_below.mp hmem).1).not_gt (Exponent.head_lt_head.mp hlt)
    have hχ := (bandGrade_iff hU).mp (hc.monomial p)
    rw [← sub_mul]
    exact G.right hproj (hχ.weaken hpos)
  have hh := G.sum H
  rw [Finset.sum_sub_distrib] at hh
  have ht := G.sub (hp.endpoint i) hh
  dsimp only [Y] at ht
  rw [sub_sub_cancel] at ht
  rw [S.physicalModel_waves _ _ _ _ _ hκ hp.order]
  exact ht

theorem transition_root (hφ : ∀ u, toBand l x (r u) = φ u)
    (h : S.Regular B) (hJ : IsUnit J.det) (hW : S.budget I κ ⊆ short I N)
    (hκ : 0 < κ) (ha : a ≤ κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (he : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - waveCoeff r J B i p w))
    (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.implicitRoot J B i)) :=
  S.compare_physical hU r Z hφ h hW hJ hc hp.positive ha
    (fun j => (hp.small j).weaken hp.positive.le) (fun j => (hp.small j).value)
    (S.transition_residual hU hκ hc hp he) i

end Hilbert16.Flags.Spectrum
