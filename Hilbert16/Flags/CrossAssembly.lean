module

public import Hilbert16.Flags.Exchange

@[expose] public section

/-! The same formal tree works on all test families, since its
coefficients depend only on the two arrays and the inverse slope. -/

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


open Expansion
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (U V₀ : Tree n Y (q+1))

def Exchanges (C E : ScalarArray (Point n Y → ℂ)) (N : Tree n Y (q+1)) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {Z d : ι → ℂ} {x z y : ι → Point n Y}
    {hz : Tendsto (Complex.re ∘ Z) l atTop},
    PivotExchange x z y hz d U C → Exchange x z y hz d V₀ E → Tree.Crossing x y Z l N

theorem assemble (A : Subring (Point n Y → ℂ)) (hc : ∀ p k,C p k ∈ A)
    (hi : (C 0 1)⁻¹ ∈ A) (he : ∀ p k,E p k ∈ A)
    (hu : U.Clean) (hp : U.Legal J) (hv : V₀.Legal J)
    (hd : P d₀) (hr : d₀.root = E 0 0) (hj : ∀ T,P T → T.Legal J) (h₀ : P 0)
    (hA : ∀ r ∈ A,∃ T,P T ∧ T.root = r) :
    ∃ N : Tree n Y (q+1), N.root = V₀.root ∧ N.Legal J ∧ (∀ t,P (N.next t)) ∧
      (0 ∈ lowerBounds V₀.support.set → N.next 0 = d₀ ∧ 0 ∈ lowerBounds N.support.set) ∧ Exchanges U V₀ C E N := by
  obtain ⟨a,ha,hv₀⟩ := V₀.support.exists_translate
  let T := U.support.union (V₀.support.translate a)
  have ht : T.set ⊆ Ici 0 := Set.union_subset (fun _ ht => hu.1 ht) ha
  let S := ofRealSupport T ht
  have hi₁ : U.support.set ⊆ S.realSupport.set := Set.subset_union_left.trans (include_support T ht)
  have hi₂ : (V₀.support.translate a).set ⊆ S.realSupport.set := Set.subset_union_right.trans (include_support T ht)
  let B := arrayShift a E
  have hw : ∃ w,P w ∧ w.root = B 0 0 ∧ (a = 0 → w = d₀) := by
    by_cases h : a = 0
    · exact ⟨d₀,hd,by simpa [B,arrayShift,h] using hr,fun _ => rfl⟩
    obtain ⟨w,hw,he⟩ := hA (B 0 0) (he _ _)
    exact ⟨w,hw,he,fun hb => (h hb).elim⟩
  obtain ⟨w,hw,hwr,hwd⟩ := hw
  obtain ⟨D⟩ := S.attach V₀.root C (C 0 1)⁻¹ B w P A (fun t _ => hc t) hi
    (fun t _ => he _) hw hwr h₀ hA
  refine ⟨D.restore a,rfl,D.legal_restore hj,fun _ => D.child _,?_,?_⟩
  · intro hv
    have h := hv₀ (fun _ ht => hv ht)
    rw [h,D.restore_zero]
    exact ⟨D.centre.trans (hwd h), by rw [D.support]; exact fun _ ht => S.realSupport_nonneg ht⟩
  intro I l Z d x z y hz p f
  exact D.signed_crossing x y hz (p.solve hp.unroll.1 hi₁) (f.shift hv.unroll.1 hi₂)

end Hilbert16.Flags.Spectrum
