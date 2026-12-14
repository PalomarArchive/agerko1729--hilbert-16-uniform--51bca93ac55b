module

public import Hilbert16.Insertion.UnitCentre
public import Hilbert16.Insertion.DirectExit

@[expose] public section

/-! Restoring the index after direct promotion on a subsequence. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Language
open Box
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {σ : ℕ → ℕ} {hs : StrictMono σ} {P : Language}

theorem Promotion.of_sub (T : P.Promotion (S.sub σ hs)) : Nonempty (P.Promotion S) := by
  let R : Axis.Calibrated S.C T.D.box :=
    ⟨σ ∘ T.R.σ,hs.comp T.R.inc,T.R.forward,T.R.width,T.R.hit,T.R.continuous,T.R.unit,T.R.unique⟩
  have h : R.Range := ⟨T.range.dim,T.range.fixed,T.range.param,T.range.height⟩
  refine ⟨⟨T.D,R,h,?_,T.monomial,T.v,T.nonzero,T.transverse,T.mass⟩⟩
  let U := Change.subseq B.box σ hs
  have he : h.change = U.compose T.range.change := by rfl
  rw [he]
  exact ⟨(B.compatible_sub σ hs).compose T.record.1,
    fun L hl => P.records.compose B (B.sub σ hs) T.D U T.range.change L (P.records.sub _ _ _ _)
      (T.record.2 _ (hl.pull hs.tendsto_atTop))⟩

end Hilbert16.Elimination.Language

namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Flags
variable {K : GraphRules} (W : K.WidthRules)
  {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
include W

theorem unit_escape (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    {L : HitFloor} (hw : L.Visible S.w) {D : Box} (I : Axis.CentreImage S.C D) (ht : I.Escapes) :
    Nonempty ((K.language Conditioned.records).Promotion S) := by
  let U := S.sub I.σ I.inc
  let R : U.W.First U.C.H := ⟨T.order,T.coeff,T.analytic,T.nonzero,T.limit⟩
  have hd := U.direct_of_unit R hc (I.escapes_mass ht)
  obtain ⟨V⟩ := W.direct U (hs.sub _ _) (hw.pull I.inc.tendsto_atTop) hd
  exact V.of_sub

theorem unit_narrow (hs : K.Placed S) (T : S.W.First S.C.H) (hc : T.coeff A.rest.b ≠ 0)
    {L : HitFloor} (hw : L.Visible S.w) (hm : (S.floor hw).Negligible S.mass) :
    Nonempty ((K.language Conditioned.records).Promotion S) :=
  W.direct S hs hw (S.direct_of_unit T hc (hm.div ((S.floor_w hw).pow _)).zero)

end Hilbert16.Insertion.GraphRules.WidthRules
