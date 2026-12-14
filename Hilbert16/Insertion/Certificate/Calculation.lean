module

public import Hilbert16.Insertion.Certificate.Model
public import Hilbert16.Insertion.Calculated

@[expose] public section

/-! # Certificates survive calculation from signed inputs -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Calculated
open Elimination Flags
variable {D : Chart} {L : HitFloor} {S : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)
include h

theorem certificate {K : GraphRules} (d : K.Differential) (w : K.WidthRules)
    {g} (hg : K.Signed D g) (hs : ∀ u ∈ S,K.Signed D u) {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
    (H : Certified.Model K R D L p) (hi : ∀ u ∈ S, Certified K R L p u)
    (ho : ∀ u : D.box.Y →L[ℝ] ℝ, Certified K R L p (u ∘ Prod.snd))
    (hw : ∀ a, 0 ≤ a → Certified K R L p (D.W.monomial a)) :
    Certified K R L p f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact Certified.from_base (p := p) (H.constants r)
  | ordinary u => exact ho u
  | weight a ha => exact hw a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv hf k ih => exact ih.inv k (hf.signed d w hg hs).mem w
  | diff _ v ih => exact H.diff ih v
  | germ _ he ih => exact ih.congr he

end Hilbert16.Insertion.Calculated

