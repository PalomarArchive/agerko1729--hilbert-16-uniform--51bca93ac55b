module

public import Hilbert16.Insertion.OneOrdinary

@[expose] public section

/-! The remaining centre cases of the joint induction. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable (K : GraphRules)

abbrev conditioned := K.language Conditioned.records

/-- Lift obligations when the ordinary base zeros a nonzero leading germ. -/
structure Recursive : Prop where
  bounded : ∀ {B F A m} (S : Site B F A m), K.Placed S → (∃ L : HitFloor, L.Visible S.mass) →
    ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 → ∀ I : K.conditioned.Image S,
    Nonempty I.chart.BoundedLift → Nonempty (K.conditioned.Rescaling S)
  escape : ∀ {B F A m} (S : Site B F A m), K.Placed S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Visible S.mass → ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 →
    ∀ I : K.conditioned.Image S, I.chart.Escapes → Nonempty (K.conditioned.Promotion S)
  narrow : ∀ {B F A m} (S : Site B F A m), K.Placed S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Negligible S.mass → ∀ T : S.W.First S.C.H, T.coeff A.rest.b = 0 →
    ¬ (S.floor hw).Negligible (S.lower.values (S.W.monomial T.order)) →
    K.conditioned.Skeleton S.lower S.C.H (S.floor hw) → Nonempty (K.conditioned.Promotion S)

variable {K} (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive)
include W U V

theorem constructions : K.conditioned.Constructions where
  first := K.first _
  normal_sub _ _ h := Signed.sub h
  simple := W.simple
  site := K.site _
  site_sub _ h := Placed.sub h
  mass := K.mass _
  restrict S h _ := K.restrict _ S h
  expanded S hs hv D r hr a _ := K.expanded _ S hs hv D r hr a
  bounded S hs hv I h := by
    obtain ⟨T⟩ := mass_first S hs hv
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact V.bounded S hs hv T hc I h
    obtain ⟨R⟩ := h
    exact W.unit_bounded U S hs T hc (I.chart.immediate_lift R T hc)
  escape S hs L hw hv I h := by
    obtain ⟨T⟩ := mass_first S hs ⟨_,hv⟩
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact V.escape S hs L hw hv T hc I h
    exact W.unit_escape S hs T hc hw I.chart h
  realize S hs L hw hn h := by
    rcases (K.mass Conditioned.records S hs).1.order with hz | ⟨⟨T⟩⟩
    · exact W.direct S hs hw (Or.inl (Box.identical_of_nearby hz))
    by_cases hc : T.coeff S.lower.box.b = 0
    swap
    · exact W.unit_narrow S hs T hc hw hn
    by_cases he : (S.floor hw).Negligible (S.lower.values (S.W.monomial T.order))
    · exact W.direct S hs hw (S.direct_of_small T (S.floor_w hw) he)
    exact V.narrow S hs L hw hn T hc he h

theorem exact_signed {B : Chart} {F : B.Scalar} (h : K.Signed B F) : ¬ B.box.Isolated F := by
  intro hi
  rcases h.order with hz | ⟨⟨T⟩⟩
  · exact (Box.identical_of_nearby hz).not_isolated hi
  exact (constructions W U V).exact (B := B) (F := B.W.normalize T.order F)
    ⟨h.normalize T.order,Box.bounded_of_limit T.limit.self_of_nhds⟩ (hi.transfer (B.W.same _ _))

end Hilbert16.Insertion.GraphRules
