module

public import Hilbert16.Flags.ScalarSamples

@[expose] public section

/-! At the upper root, first pass to the neighbouring input for
the old graph. Only then pass along the new implicit variable in
the lower graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)

variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}


open Expansion Implicit
variable {x y hz}

def lowerTerms (U : Tree n Y (q+1)) (z : ι → Point n Y) (t : ℝ) := (U.next t).root ∘ z

structure Exchange (x z y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (d : ι → ℂ) (U : Tree n Y (q+1)) (E : ScalarArray (Point n Y → ℂ)) : Prop where
  across : Tree.Crossing x z Z l U
  track : ∀ t,Nonempty (ScalarTrack hz (pullAt y) t d (lowerTerms U z) E)

structure PivotExchange (x z y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (d : ι → ℂ) (U : Tree n Y (q+1)) (C : ScalarArray (Point n Y → ℂ)) : Prop
    extends Exchange x z y hz d U C where
  large : ∀ a,Rate l (Complex.re ∘ Z) a (U.root ∘ x)
  small : ∀ a,Rate l (Complex.re ∘ Z) a ((C 0 0) ∘ y)
  slope : ∃ (j : ScalarTrack hz (pullAt y) 0 d (lowerTerms U z) C) (J : ℂ),
    J ≠ 0 ∧ Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)

variable {z : ι → Point n Y} {U : Tree n Y (q+1)} {a : ℝ}

theorem lowerTerms_off (ho : ∀ t ∉ U.support.set,U.next t = 0) {t : ℝ} (ht : t ∉ U.support.set) :
    lowerTerms U z t = 0 := by
  unfold lowerTerms
  rw [ho t ht,Tree.zero_root]
  rfl

theorem PivotExchange.solve (h : PivotExchange x z y hz d U C)
    (ho : ∀ t ∉ U.support.set,U.next t = 0) (hi : U.support.set ⊆ S.realSupport.set) :
    S.BandSolve hz (pullAt y) d (U.root ∘ x) U.support (lowerTerms U z) C (C 0 1)⁻¹ := by
  obtain ⟨j,J,hJ,hm⟩ := h.slope
  have ht : weighted Z (lowerTerms U z) = Tree.crossingTerm z Z U := funext (weighted_eq _ _)
  apply BandRows.solve _ h.large h.small j hJ hm
  exact ⟨hi,fun _ hv => lowerTerms_off ho hv,ht.symm ▸ h.across,fun t _ => h.track t⟩

theorem Exchange.shift (h : Exchange x z y hz d U E)
    (ho : ∀ t ∉ U.support.set,U.next t = 0) (hi : (U.support.translate a).set ⊆ S.realSupport.set) :
    S.BandRows hz (pullAt y) d (weight Z (-a) * (U.root ∘ x)) (U.support.translate a)
      (fun t => lowerTerms U z (t-a)) (arrayShift a E) := by
  refine ⟨hi,fun _ ht => lowerTerms_off ho ht,?_,fun t _ => ?_⟩
  · have ht : weighted Z (fun t => lowerTerms U z (t-a)) =
        (fun t => weight Z (-t)*lowerTerms U z (t-a)) := funext (weighted_eq _ _)
    rw [ht]
    exact Support.Transitions.translate a h.across
  obtain ⟨j⟩ := h.track (t-a)
  exact ⟨j.shift a t⟩

end Hilbert16.Flags.Spectrum
