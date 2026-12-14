module

public import Hilbert16.Flags.TranslateCut

@[expose] public section

/-! Implicit substitution in a signed output. The regular
pivot needs no shift. The output shift is cancelled when
reading the resulting formal coefficients. -/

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
variable {a : ℝ}

def OutputTree.restore (a : ℝ) : Tree n Y (q+1) := .step F (S.realSupport.translate (-a)) (fun t => D.tree.next (t+a))

theorem OutputTree.legal_restore [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (h : ∀ r,P r → r.Legal J) : (D.restore a).Legal J := by
  refine ⟨fun t ht => D.off _ ?_,fun _ => h _ (D.child _)⟩
  simpa only [Support.translate,Set.mem_ofPred_eq,sub_neg_eq_add] using ht

theorem OutputTree.restore_zero : D.restore 0 = D.tree := by
  have he : S.realSupport.translate (-0) = D.tree.support := by
    rw [D.support]; ext t; simp [Support.translate]
  unfold restore
  simp only [he,add_zero]
  nth_rewrite 1 [← D.field]
  cases D.tree
  rfl

theorem OutputTree.signed_crossing
    (hp : S.BandSolve hz (pullAt y) d K V v C H)
    (hf : S.BandRows hz (pullAt y) d (weight Z (-a) * (F ∘ x)) W w E) :
    Tree.Crossing x y Z l (D.restore a) := by
  let f := readCoeff (pullAt y) (S.output C H E)
  have ht := hp.output hf
  have he : weighted Z f = (fun t => weight Z (-t) * f t) := funext (weighted_eq Z f)
  change Support.Transitions _ _ _ _ (weighted Z f) at ht
  rw [he] at ht
  have hv := ht.translate (-a)
  have ho : weight Z (- -a) * (weight Z (-a) * (F ∘ x)) = F ∘ x := by
    rw [← mul_assoc,weight_mul,neg_add_cancel]
    ext; simp [weight]
  have h₁ : Tree.crossingTerm y Z (D.restore a) = (fun t => weight Z (-t) * f (t- -a)) := by
    funext t
    rw [sub_neg_eq_add]
    change weight Z (-t) * ((D.tree.next (t+a)).root ∘ y) = _
    rw [D.coeff];rfl
  unfold Tree.Crossing
  rw [h₁]
  rw [ho] at hv
  exact hv

end Hilbert16.Flags.Spectrum
