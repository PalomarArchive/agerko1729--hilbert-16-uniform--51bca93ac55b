module

public import Hilbert16.Insertion.CentreDivisor

@[expose] public section

/-! Restriction of a rational differential presentation to the
derivative centre, with the same numerical floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {X α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (W : K.WidthRules) (hg : K.good G) (hf : K.Signed G.chart F)
  {L : HitFloor} {N : ℝ} (hw : ∀ᶠ i in atTop, |A.w F m i| ≤ N * L.r i)
  {H : StateGraph M A.rest} (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
  {R : Subring (X → ℝ)} {p : B.X × B.Y → X}
include W hg hf hw he

theorem Cleared.preserves_centre : Cleared.Preserves R G.chart H.chart L L p (StateGraph.embed C) := by
  have hb := W.slope (GraphRules.Signed.pivot C hf) (bounded_of_limit (A.root_contact C).base)
  exact fun _ _ hd => Divisor.centre C (W.tame G hg) hb hw he hd

theorem Cleared.Model.centre (h : Cleared.Model R G.chart L p) (ht : Cleared (D := G.chart) R L p F) :
    Cleared.Model R H.chart L (p ∘ StateGraph.embed C) ∧
      Cleared (D := H.chart) R L (p ∘ StateGraph.embed C) C.H := by
  have hd := Cleared.preserves_centre (R := R) (p := p) C W hg hf hw he
  refine ⟨h.root H.W (h.jet ht (m-1) A.dir) (A.root_contact C) hd,?_⟩
  rw [← GraphRules.preMass_eq (B := G.chart) C]
  exact (h.mass ht C).pull (A.root_contact C).nearby hd

end Hilbert16.Insertion
