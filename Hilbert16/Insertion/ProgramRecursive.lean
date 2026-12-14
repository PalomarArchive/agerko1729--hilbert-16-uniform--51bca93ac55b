module

public import Hilbert16.Insertion.ProgramUnit
public import Hilbert16.Insertion.ProgramNonunit
public import Hilbert16.Insertion.ProgramExact

@[expose] public section

/-! Shifted-centre re-expansion with a known sequence of solves.
Promotions are only required when the first coefficient vanishes
at the base and the monomial root dominates the height. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable (K : GraphRules)

structure Reopening : Prop where
  bounded : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image),
    (∃ L : HitFloor, L.Visible S.site.mass) → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    Nonempty I.lift.BoundedLift → Nonempty S.Scale
  escape : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (I : S.Image) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Visible S.site.mass → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    S.site.slow T.order → I.lift.Escapes → Nonempty (X.Result F)
  narrow : ∀ {X : Vertex K} {F A m} (S : X.Centre F A m) (L : HitFloor) (hw : L.Visible S.site.w),
    (S.site.floor hw).Negligible S.site.mass → ∀ T : S.H.W.First S.C.H, T.coeff A.rest.b = 0 →
    S.site.slow T.order → Plan K S.lower S.C.H (S.site.floor hw) → Nonempty (X.Result F)

variable {K} (W : K.WidthRules) (U : K.Parameters) (H : Reopening K)
include W U H

theorem feedback : Feedback K where
  bounded S I hv h := by
    obtain ⟨T⟩ := GraphRules.mass_first S.site S.placed hv
    by_cases hc : T.coeff S.lower.box.b = 0
    · exact H.bounded S I hv T hc h
    obtain ⟨V⟩ := h
    exact S.unit W U T hc (I.lift.immediate_lift V T hc)
  escape S I L hw hv he := by
    obtain ⟨T⟩ := GraphRules.mass_first S.site S.placed ⟨_,hv⟩
    by_cases hc : T.coeff S.lower.box.b = 0
    · by_cases hs : S.site.slow T.order
      · exact H.escape S I L hw hv T hc hs he
      exact S.nonunit W hw T hc hs
    let J := S.sub I.lift.σ I.lift.inc
    let R : J.H.W.First J.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
    have hd := J.site.direct_of_unit R hc (I.lift.escapes_mass he)
    obtain ⟨V⟩ := J.direct W (hw.pull I.lift.inc.tendsto_atTop) hd
    exact ⟨V.of_sub⟩
  realize S L hw hm P := by
    rcases K.order S.H S.good S.mass with hz|⟨⟨T⟩⟩
    · exact S.direct W hw (Or.inl (identical_of_nearby hz))
    by_cases hc : T.coeff S.lower.box.b = 0
    swap
    · exact S.direct W hw (S.site.direct_of_unit T hc (hm.div ((S.site.floor_w hw).pow _)).zero)
    by_cases hs : S.site.slow T.order
    · exact H.narrow S L hw hm T hc hs P
    exact S.nonunit W hw T hc hs

end Hilbert16.Insertion.Vertex
