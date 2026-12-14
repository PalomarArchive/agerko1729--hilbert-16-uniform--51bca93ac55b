module

public import Hilbert16.Insertion.UnitBounded
public import Hilbert16.Insertion.UnitEscape
public import Hilbert16.Elimination.Modes

@[expose] public section

/-! The exact induction closes with at most one ordinary variable. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)

theorem unit_of_dim {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}
    (S : Site B F A m) (T : S.W.First S.C.H) (h : B.box.dim ≤ 1) : T.coeff A.rest.b ≠ 0 := by
  have he : A.rest.dim = 0 := by have := A.dim; omega
  have : Subsingleton A.rest.Y := Module.finrank_zero_iff.mp he
  intro hc
  exact T.nonzero (Eventually.of_forall fun y => (congrArg T.coeff (Subsingleton.elim y A.rest.b)).trans hc)

theorem mass_first {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}
    (S : Site B F A m) (h : K.Placed S) (hv : ∃ L : HitFloor, L.Visible S.mass) : Nonempty (S.W.First S.C.H) := by
  rcases (K.mass Conditioned.records S h).1.order with hz | ht
  · obtain ⟨L,hl⟩ := hv
    obtain ⟨i,hi,hh⟩ := ((A.rest.hits.eventually (hz.filter_mono A.rest.ranges_le_nearby)).and hl.nonzero).exists
    exact (hh hi).elim
  exact ht

def oneOrdinary (K : GraphRules) (B : Box) (F : B.Scalar) := B.dim ≤ 1 ∧ Language.unbundle K.Signed B F

def oneCalculus (K : GraphRules) (W : K.WidthRules) (U : K.Parameters) : Calculus where
  eligible := K.oneOrdinary
  normalized := K.oneOrdinary
  first := by
    rintro B F ⟨hd,n,M,h⟩
    rcases h.order with hi | ⟨⟨T⟩⟩
    · exact ⟨id,strictMono_id,Or.inl (Box.identical_of_nearby hi)⟩
    have hk := h.normalize T.order
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨hd,n,M,hk⟩,M.same _ _,
      hk.differentiated.limits T.analytic T.limit,T.nonzero⟩⟩
  operations := by
    rintro B F ⟨hd,n,M,h⟩ g A m _ _ _ hc
    obtain ⟨S,hs⟩ := K.site Conditioned.records ⟨B,n,M⟩ F h A m hc
    refine ⟨S.C,?_,?_⟩
    · intro σ hσ _
      have hd' : A.rest.dim ≤ 1 := by have := A.dim; omega
      exact ⟨hd',_,(S.sub σ hσ).W,((K.restrict Conditioned.records S hs).1.sub σ hσ)⟩
    intro ht
    obtain ⟨T⟩ := mass_first S hs ⟨_,ht.visible⟩
    have hu := unit_of_dim S T hd
    obtain ⟨J⟩ := W.unit_bounded U S hs T hu ((Axis.immediate T hu).boundedLift ht)
    obtain ⟨u,hu,hl⟩ := J.expanded.bounded J.bounded
    exact ⟨J.D.box,J.E,J.R.field,u,J.range.dim,⟨J.range.dim.trans hd,_,J.D.W,J.normal⟩,
      ⟨J.R.lift⟩,hl,⟨J.reference.comparison hu⟩⟩

include W U in
theorem exact_one {B : Chart} {F : B.Scalar} (h : K.Signed B F) (hd : B.box.dim ≤ 1) : ¬ B.box.Isolated F :=
  (K.oneCalculus W U).exact B.box F ⟨hd,_,B.W,h⟩

end Hilbert16.Insertion.GraphRules
